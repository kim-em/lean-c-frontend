/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import Std.Data.HashSet
import LeanCFrontend.Syntax.Cst
import LeanCFrontend.Syntax.Attr
import LeanCFrontend.Syntax.Lexer
import LeanCFrontend.Dialect
import LeanCFrontend.Util.Sort

/-!
# The parser

A recursive-descent parser for the token stream, with precedence climbing
for binary operators. It tracks which identifiers are typedef names in each
scope, as C requires (C11 6.7.8: a typedef name is a type specifier).
Looking up and binding a name take constant time, whatever the nesting
depth (see `Names`).

**Recovery.** A syntax error inside an external declaration or a statement
is recorded, and parsing resumes at the next declaration or statement
boundary, or, for an error in the parenthesised header of a `for`, `if`,
`while` or `switch` or in an array declarator's brackets, after the `)` or
`]` that closes it, with the statement's body or the declaration still
parsed (`bracketed`). The scopes that the discarded syntax opened are
closed; the names it declared in the scopes that remain open stay declared,
as in GCC: after `int T = ;` the name `T` is an object even where it was a
typedef name, so later diagnostics are genuine. Tokens inside brackets that
the discarded syntax opened (a member list, a parameter list) are never
taken for the start of the next declaration.

**Dialects.** GNU-only productions (statement expressions, case ranges,
range designators, empty member lists and extra `;` in them) and GNU
spellings (binary constants before C23, the `\e` escape) are errors
outside the `gnu*` dialects, except under `__extension__` and in system
headers, as with GCC's `-pedantic-errors`.

**Pragmas.** As in GCC, pragmas whose position matters (`#pragma pack`,
`#pragma GCC diagnostic` and the like, see `positionalPragma`) may appear
between declarations, statements and members, and before a sub-statement,
which they do not replace. Every other pragma, which GCC ignores wherever it
appears, is taken out of the token stream and kept at the next item
boundary.

**Syntax only.** The parser keeps syntax that the elaborator rejects, such as
`asm goto` and `asm` constraints outside the supported subset, and
`_Complex` types, so the parse emits
(`--emit=parse`, `--emit=parse-roundtrip`) accept them.

**Bounded nesting.** Every recursion on depth the input controls (nested
expressions, call arguments and subscripts, generic selections, type names
and specifiers, declarators, initialiser lists, statements and attribute
arguments) goes through `nest`, and is bounded by `maxNesting`. Chains of
binary, postfix and comma operators and of declarator suffixes, which are
built iteratively, count the height of the trees they build, including
their operands (see `measured`), towards the same bound. Exceeding it is a
"too deeply nested" error, not stack exhaustion; every later phase can then
recurse over the tree safely.

**State.** No parsing function holds the whole state across a sub-parse:
that would share the binding table, so that its next update copies it.
Recovery keeps a `Mark` instead.
-/

namespace LeanCFrontend.Syntax

open Std

/-- The bound on syntactic nesting depth (C11 5.2.4.1 requires at least 63
levels of parentheses and 127 of blocks). -/
def maxNesting : Nat := 1024

/-- The bindings of ordinary identifiers in the open scopes. A binding is
packed into a `Nat`: twice the index of the scope it was made in, plus 1 for
a typedef name. Lookup and binding take constant time, whatever the
nesting depth. -/
structure Names where
  /-- The innermost binding of each bound name. -/
  top : HashMap String Nat := {}
  /-- For each name bound in more than one open scope, its other bindings,
  innermost first. -/
  outer : HashMap String (List Nat) := {}
  /-- Bindings under `top`, read only: a name not in `top` has its binding
  here (the reconstruction test's context, `reparse`, shared and not
  copied). -/
  base : HashMap String Nat := {}
  deriving Inhabited

namespace Names

def pack (scope : Nat) (isTypedef : Bool) : Nat := 2 * scope + (if isTypedef then 1 else 0)

/-- The innermost binding of `n`, packed (`pack`). -/
@[inline] def current (ns : Names) (n : String) : Option Nat :=
  match ns.top.get? n with
  | some v => some v
  | none => if ns.base.isEmpty then none else ns.base.get? n

/-- Whether the innermost binding of `n` is a typedef name (`lookup`),
without building the binding. -/
@[inline] def isTypedef (ns : Names) (n : String) : Bool :=
  let v := ns.top.getD n 0
  if v % 2 == 1 then true
  -- 0: unbound in `top`, or bound in scope 0 as an ordinary identifier.
  else v == 0 && !ns.base.isEmpty && !ns.top.contains n && ns.base.getD n 0 % 2 == 1

/-- The innermost binding of `n`: its scope and whether it is a typedef
name. -/
def lookup (ns : Names) (n : String) : Option (Nat × Bool) :=
  ns.current n |>.map fun v => (v / 2, v % 2 == 1)

/-- Remove the innermost binding of `n`, uncovering the next one. -/
def unbind (ns : Names) (n : String) : Names :=
  let ⟨top, outer, base⟩ := ns
  match outer.get? n with
  | some (v :: rest) =>
    ⟨top.insert n v, if rest.isEmpty then outer.erase n else outer.insert n rest, base⟩
  | _ => ⟨top.erase n, outer, base⟩

/-- Bind `n` in scope `i`, the innermost; returns the binding it replaces
in that scope, if any. -/
def bind (ns : Names) (i : Nat) (n : String) (isTypedef : Bool) : Names × Option Bool :=
  let cur := ns.current n
  let ⟨top, outer, base⟩ := ns
  match cur with
  | some v =>
    if v / 2 == i then (⟨top.insert n (pack i isTypedef), outer, base⟩, some (v % 2 == 1))
    else
      let outer := outer.insert n (v :: (outer.getD n []))
      (⟨top.insert n (pack i isTypedef), outer, base⟩, none)
  | none => (⟨top.insert n (pack i isTypedef), outer, base⟩, none)

end Names

/-- The parts of the parser's state (`PState.cold`) that do not change
while parsing, or change only with `log`. They are kept apart from the rest
so that rebuilding the state, which happens for every token, rebuilds fewer
fields (the compiled code touches every field of a structure it rebuilds).
`PState` reads them through functions of the same names. -/
structure PCold where
  dialect : Dialect
  /-- The target is x86-64, for the C23 syntax checks of the attributes
  GCC 14 knows there only (`x86AttrArities`) on statements, whose
  attributes the parser drops (#389). -/
  x86 : Bool := false
  /-- Pragmas lifted out of the token stream (see `liftPragmas`), each with
  the index of the token that followed it, in order. -/
  lifted : Array (Nat × SrcPos × String) := #[]
  /-- When pragmas were lifted out of the stream, the index of each token of
  `toks` in the stream as given (the one that `Loc.first` and `Loc.last`
  index); otherwise empty, and the indices are the same. -/
  orig : Array Nat := #[]
  /-- The index of each lifted pragma in the stream as given. -/
  liftedAt : Array Nat := #[]
  /-- Record the context of every token (`nameLog`, `ctxAt`), for the
  reconstruction test (`parseLogged`). -/
  log : Bool := false
  /-- With `log`: every change of the innermost binding of a name, in
  order: the name and its binding after the change (1 + the packed
  binding, `Names.pack`, or 0 for none). -/
  nameLog : Array (String × Nat) := #[]
  /-- With `log`: for each token of the stream as given, the context in
  which it was last consumed (`Context.pack`). -/
  ctxAt : Array Nat := #[]
  /-- With `log`: each attribute specifier read, `__attribute__((...))`
  or `[[...]]`, from its first token to its last (in the order read; a
  specifier read again after a rollback is there again). -/
  specifiers : Array Loc := #[]
  deriving Inhabited

structure PState where
  cold : PCold
  toks : Array Token
  pos : Nat := 0
  /-- The bindings of ordinary identifiers in the open scopes. -/
  names : Names := {}
  /-- For each open scope, innermost last, the names bound in it, so that
  closing it removes exactly their bindings. -/
  scopeNames : Array (Array String) := #[#[]]
  diags : Array Diagnostic := #[]
  depth : Nat := 0
  /-- The greatest effective depth reached since the last `measured` began:
  nesting depth, plus the length of operator chains. See `measured`. -/
  peak : Nat := 0
  /-- Inside `__extension__`: GNU-only syntax is allowed. -/
  ext : Bool := false
  /-- The source regions parsed under `__extension__`, first and last
  token, for the elaborator's GNU checks (`TranslationUnit.extRegions`). -/
  extRegions : Array (SrcPos × SrcPos) := #[]
  /-- The first lifted pragma not yet placed in the tree. -/
  liftedNext : Nat := 0

-- The fields of `PState.cold`, read as fields of `PState`.
@[inline] def PState.dialect (s : PState) : Dialect := s.cold.dialect
@[inline] def PState.x86 (s : PState) : Bool := s.cold.x86
@[inline] def PState.lifted (s : PState) : Array (Nat × SrcPos × String) := s.cold.lifted
@[inline] def PState.orig (s : PState) : Array Nat := s.cold.orig
@[inline] def PState.liftedAt (s : PState) : Array Nat := s.cold.liftedAt
@[inline] def PState.log (s : PState) : Bool := s.cold.log
@[inline] def PState.nameLog (s : PState) : Array (String × Nat) := s.cold.nameLog
@[inline] def PState.ctxAt (s : PState) : Array Nat := s.cold.ctxAt
@[inline] def PState.specifiers (s : PState) : Array Loc := s.cold.specifiers

/-- The binding of `n` in `names` as `PState.nameLog` records it. -/
@[inline] def Names.logValue (names : Names) (n : String) : Nat :=
  match names.current n with
  | some v => v + 1
  | none => 0

/-- `PState.logName` with `PState.log`. -/
@[noinline] def PState.logNameCore (s : PState) (n : String) : PState :=
  let nl := s.nameLog
  let s := { s with cold.nameLog := #[] }
  { s with cold.nameLog := nl.push (n, s.names.logValue n) }

/-- Record the binding of `n` in `nameLog` (with `PState.log`). The flag
is tested apart from the update (`logNameCore`), which the compiler would
otherwise begin before the test. -/
@[inline] def PState.logName (s : PState) (n : String) : PState :=
  if s.log then s.logNameCore n else s

/-- The context of a token for the reconstruction test: the length of the
name log (`PState.nameLog`) when it was consumed, the number of open
scopes, and whether it was under `__extension__`, packed as one number. -/
structure Context where
  names : Nat
  scopes : Nat
  ext : Bool
  deriving Inhabited, Repr

@[inline] def Context.pack (c : Context) : Nat :=
  4194304 * c.names + 2 * c.scopes + (if c.ext then 1 else 0)

@[inline] def Context.unpack (n : Nat) : Context :=
  { names := n / 4194304, scopes := n % 4194304 / 2, ext := n % 2 == 1 }

/-- A syntax error that abandons the current declaration or statement. -/
structure PError where
  diag : Diagnostic
  deriving Inhabited

abbrev P := EStateM PError PState

namespace P

def peekTok : P Token := do
  let s ← get
  if h : s.pos < s.toks.size then return s.toks[s.pos] else return s.toks.back?.getD default

def peekAt (k : Nat) : P TokKind := do
  let s ← get
  return (s.toks[s.pos + k]?.map (·.kind)).getD .eof

def peek : P TokKind := return (← peekTok).kind

/-- The index of the token `i` of the stream in the stream as given
(`PState.orig`). -/
@[inline] def origIdx (s : PState) (i : Nat) : Nat :=
  if s.orig.isEmpty then i else s.orig[i]?.getD i

/-- The location of a node that starts at the current token. -/
def loc : P Loc := do
  let s ← get
  let pos := if h : s.pos < s.toks.size then s.toks[s.pos].pos else (s.toks.back?.getD default).pos
  let i := origIdx s s.pos
  return { pos, first := i, last := i }

/-- `l`, for a node that ends at the last token consumed. -/
def fin (l : Loc) : P Loc := do
  let s ← get
  return { l with last := origIdx s (s.pos - 1) }

/-- Record an attribute specifier (with `PState.log`). -/
def logSpecifier (l : Loc) : P Unit := do
  if (← get).log then
    modify fun s =>
      let sp := s.specifiers
      let s := { s with cold.specifiers := #[] }
      { s with cold.specifiers := sp.push l }

/-- `l`, for a node that starts at the first token of `start` and ends at
the last token consumed (an operator node, at the operator, whose left
operand is `start`). -/
def span (start l : Loc) : P Loc := do
  let s ← get
  return { l with first := start.first, last := origIdx s (s.pos - 1) }

/-- The diagnostic of a GNU spelling (`Token.gnuOnly`), the token `t` at
`pos` in `toks`, consumed outside `__extension__` (`ext`) and system
headers: at the token, or for a string literal (a GNU escape in it), at the
token after it and the string literals concatenated with it, where GCC 14
reports it, as the lexer reports the other escape diagnostics
(`Syntax.lex`, #625). Not inlined, as the helpers below: a branch between
reading the state and rebuilding it would keep the compiler from
rebuilding it in place. -/
@[noinline] def gnuDiag (ext : Bool) (toks : Array Token) (pos : Nat) (t : Token)
    (diags : Array Diagnostic) : Array Diagnostic :=
  match t.gnuOnly with
  | some (id, msg) =>
    if ext || t.sysHeader then diags else
    let p := if t.kind matches .str _ then afterStrings (pos + 1) else t.pos
    diags.push (Diagnostic.error id msg (some ⟨p, p⟩))
  | none => diags
where
  /-- The place of the first token from `k` that is no string literal (the
  last token, the end of file, is none). -/
  afterStrings (k : Nat) : SrcPos :=
    if h : k < toks.size then
      if toks[k].kind matches .str _ then afterStrings (k + 1) else toks[k].pos
    else t.pos
  termination_by toks.size - k

/-- The position after `pos` in a stream of `size` tokens: the end-of-file
token is never passed. -/
@[noinline] def nextPos (pos size : Nat) : Nat := if pos + 1 < size then pos + 1 else pos

/-- Record the context of the token at `pos` (`PState.ctxAt`, with `log`). -/
@[noinline] def logCtx (pos : Nat) (s : PState) : PState :=
  let ctx := Context.pack { names := s.nameLog.size, scopes := s.scopeNames.size, ext := s.ext }
  let i := origIdx s pos
  let ca := s.ctxAt
  let s := { s with cold.ctxAt := #[] }
  { s with cold.ctxAt := if i < ca.size then ca.set! i ctx else ca }

/-- Consume the current token. A GNU spelling that the lexer let through
(see `Token.gnuOnly`) is reported here, unless GNU syntax is allowed at it:
in a GNU dialect (the lexer tags nothing there), under `__extension__`, or
in a system header. -/
def advance : P Unit := modify fun s =>
  if h : s.pos < s.toks.size then
    let pos := s.pos
    let log := s.log
    let s := { s with pos := nextPos pos s.toks.size, diags := gnuDiag s.ext s.toks pos s.toks[pos] s.diags }
    if log then logCtx pos s else s
  else s

def next : P Token := do
  let t ← peekTok
  advance
  return t

def rangeOf (p : SrcPos) : Option SrcRange := some ⟨p, p⟩

def describe : TokKind → String
  | .ident n => s!"identifier '{n}'"
  | .kw k => s!"keyword '{k.spelling}'"
  | .int _ => "integer constant"
  | .float _ => "floating constant"
  | .char _ => "character constant"
  | .str _ => "string literal"
  | .punct p => s!"'{p.spelling}'"
  | .pragma _ => "#pragma"
  | .eof => "end of file"

/-- The identifiers that are keywords only in C23. -/
def c23OnlyKeywords : List String :=
  ["alignas", "alignof", "bool", "constexpr", "false", "nullptr", "static_assert",
   "thread_local", "true", "typeof", "typeof_unqual"]

/-- Before C23, a note for a syntax error at or just after an identifier
that is a keyword in C23 (PLAN.md: C23 features are rejected with a clear
diagnostic in earlier dialects). -/
def c23KeywordNote : P (List DiagNote) := do
  let s ← get
  if s.dialect.std == .c23 then return []
  -- The current token and up to eight before it, within the current
  -- declaration or statement.
  let mut k := s.pos + 1
  while k > 0 && k + 9 > s.pos + 1 do
    k := k - 1
    let some t := s.toks[k]? | continue
    match t.kind with
    | .punct .semi | .punct .lbrace | .punct .rbrace => if k < s.pos then break
    | .ident n =>
      if c23OnlyKeywords.contains n then
        return [{ range := rangeOf t.pos,
                  message := s!"'{n}' is a keyword in C23 (-std=c23); in this dialect it is an ordinary identifier" }]
    | _ => pure ()
  return []

def fail (id msg : String) : P α := do
  let t ← peekTok
  let notes ← c23KeywordNote
  throw { diag := { Diagnostic.error id msg (rangeOf t.pos) with notes } }

def failAt (l : Loc) (id msg : String) : P α :=
  throw { diag := Diagnostic.error id msg (rangeOf l.pos) }

/-- Record an error without abandoning the parse. -/
def report (l : Loc) (id msg : String) : P Unit :=
  modify fun s => { s with diags := s.diags.push (Diagnostic.error id msg (rangeOf l.pos)) }

/-- Record a warning. -/
def warn (l : Loc) (id msg : String) : P Unit :=
  modify fun s => { s with diags := s.diags.push (Diagnostic.warning id msg (rangeOf l.pos)) }

def isPunct (p : Punct) : P Bool := return (← peek) == .punct p
def isKw (k : Keyword) : P Bool := return (← peek) == .kw k

def expectPunct (p : Punct) (ctx : String := "") : P Unit := do
  if (← isPunct p) then advance
  else
    let t ← peek
    let c := if ctx.isEmpty then "" else s!" {ctx}"
    fail "parse.expected" s!"expected '{p.spelling}'{c}, found {describe t}"

def tryPunct (p : Punct) : P Bool := do
  if (← isPunct p) then advance; return true else return false

def tryKw (k : Keyword) : P Bool := do
  if (← isKw k) then advance; return true else return false

def expectIdent (ctx : String) : P (Loc × String) := do
  let l ← loc
  match ← peek with
  | .ident n => advance; return (l, n)
  | t => fail "parse.expected" s!"expected identifier {ctx}, found {describe t}"

/-- `max`, not inlined (see `gnuDiag`). -/
@[noinline] def maxN (a b : Nat) : Nat := max a b

/-- Enter a nested construct; fails cleanly beyond `maxNesting`. -/
def nest (x : P α) : P α := do
  let d := (← get).depth
  -- The state is rebuilt in a branch of its own (see `gnuDiag`).
  if d ≥ maxNesting then
    fail "parse.too-deeply-nested" s!"too deeply nested (the limit is {maxNesting} levels)"
  else
    modify fun s => { s with depth := d + 1, peak := maxN s.peak (d + 1) }
    let r ← x
    modify fun s => { s with depth := s.depth - 1 }
    return r

/-- Run `x` and also return a bound on the height of what it built,
relative to the current depth: the greatest effective depth it reached,
less the current depth. Operator chains, built iteratively, use it to
account for the height of their operands, so that the trees they build are
no deeper than `maxNesting` either. -/
def measured (x : P α) : P (α × Nat) := do
  let (p0, d) ← modifyGet fun s => ((s.peak, s.depth), { s with peak := s.depth })
  let r ← x
  let h ← modifyGet fun s => (s.peak - d, { s with peak := maxN p0 s.peak })
  return (r, h)

/-- Record that a chain at the current depth built a tree of relative
height `h`; fails if that exceeds `maxNesting`. -/
def chainHeight (h : Nat) (what : String) : P Unit := do
  let d := (← get).depth
  if d + h ≥ maxNesting then
    fail "parse.too-deeply-nested" s!"{what} too deeply nested (the limit is {maxNesting} levels)"
  else modify fun s => { s with peak := maxN s.peak (d + h) }

-- Scopes.

def pushScope : P Unit := modify fun s => { s with scopeNames := s.scopeNames.push #[] }

/-- Remove the bindings made in the innermost scope `i` from `names`, and
return those bindings, in order. -/
def unbindScope (names : Names) (i : Nat) (ns : Array String) :
    Names × Array (String × Bool) := Id.run do
  let mut names := names
  let mut out := #[]
  for n in ns do
    match names.lookup n with
    | some (j, b) =>
      if j == i then
        out := out.push (n, b)
        names := names.unbind n
    | none => pure ()
  return (names, out)

/-- Close the innermost scope and return its bindings. (Here and below, the
fields updated are taken out of the state first, so that they are not
shared and are updated in place.) -/
def popScopeGet : P (Array (String × Bool)) := modifyGet fun s =>
  if s.scopeNames.size ≤ 1 then (#[], s) else
  let names := s.names
  let scopeNames := s.scopeNames
  let s := { s with names := {}, scopeNames := #[] }
  let i := scopeNames.size - 1
  let (names, out) := unbindScope names i scopeNames[i]!
  let s := { s with names, scopeNames := scopeNames.pop }
  (out, if s.log then out.foldl (fun s (n, _) => s.logName n) s else s)

def popScope : P Unit := do let _ ← popScopeGet

def withScope (x : P α) : P α := do
  pushScope
  let r ← x
  popScope
  return r

def declareName (name : String) (isTypedef : Bool) : P Unit := modify fun s =>
  let names := s.names
  let scopeNames := s.scopeNames
  let s := { s with names := {}, scopeNames := #[] }
  let i := scopeNames.size - 1
  let (names, old) := names.bind i name isTypedef
  -- A new binding is listed with its scope, to be removed when the scope
  -- closes; file scope (0) is never closed.
  let scopeNames := if old.isNone && i != 0 then scopeNames.modify i (·.push name) else scopeNames
  { s with names, scopeNames }.logName name

/-- What recovery restores: the position to resume from, the size of the
scope stack, the nesting depth and its peak (`measured`), and the
`__extension__` state. (Only these are kept, not the whole state: holding
a state would share, and so copy on the next update, the binding table.) -/
structure Mark where
  pos : Nat
  scopes : Nat
  depth : Nat
  peak : Nat
  ext : Bool

def mark : P Mark := do
  let s ← get
  return { pos := s.pos, scopes := s.scopeNames.size, depth := s.depth, peak := s.peak, ext := s.ext }

/-- Close the scopes opened since `m`, and restore its depth, peak and
`__extension__` state (the peak keeps the heights measured before `m` of
what the enclosing construct still holds, such as earlier parameters). The bindings made since `m` in the scopes that
remain open are kept: a declarator that was read declared its name, as in
GCC, even if its declaration then failed (after `int T = ;` the name `T`
is an object, also where it was a typedef name). -/
def rollback (m : Mark) : P Unit := do
  while (← get).scopeNames.size > m.scopes do popScope
  modify fun s => { s with depth := m.depth, peak := m.peak, ext := m.ext }

/-- Run `x` with GNU-only syntax allowed (after `__extension__`). -/
def withExt (x : P α) : P α := do
  let old := (← get).ext
  let first := (← peekTok).pos
  modify fun s => { s with ext := true }
  let r ← x
  modify fun s =>
    let last := (s.toks[s.pos - 1]?.map (·.pos)).getD first
    { s with ext := old, extRegions := s.extRegions.push (first, last) }
  return r

def isTypedefName (name : String) : P Bool := return (← get).names.isTypedef name

/-- Whether a pragma is `STDC FENV_ACCESS`, whose position C restricts
(C11 7.6.1p2). -/
def fenvAccessPragma (text : String) : Bool :=
  let words := (text.map fun c => if c.isWhitespace then ' ' else c).splitOn " " |>.filter (!·.isEmpty)
  words.take 2 == ["STDC", "FENV_ACCESS"]

/-- `takeLifted`, when a lifted pragma is due. -/
def takeLiftedCore : P (Array (Loc × String)) := do
  let s ← get
  let mut i := s.liftedNext
  let mut out := #[]
  let mut inside := #[]
  while h : i < s.lifted.size do
    let (k, p, t) := s.lifted[i]
    if k > s.pos then break
    let j := s.liftedAt[i]?.getD 0
    let l : Loc := { pos := p, first := j, last := j }
    if k < s.pos && fenvAccessPragma t then inside := inside.push l
    else out := out.push (l, t)
    i := i + 1
  if i != s.liftedNext then set { s with liftedNext := i }
  for p in inside do
    report p "pragma.fenv-access-placement" "#pragma STDC FENV_ACCESS must appear outside external \
      declarations or at the start of a compound statement, before its declarations and statements \
      (C11 7.6.1p2)"
  return out

/-- The pragmas lifted out of the token stream before the current token,
not yet placed in the tree. Item lists (the translation unit, blocks and
member lists) place them before their next item. One that came before a
token of the previous item, inside it, is placed after it; but `STDC
FENV_ACCESS` may appear only between external declarations and at the
start of a compound statement, so that one is an error, and dropped (one
placed elsewhere in an item list the elaborator reports). -/
def takeLifted : P (Array (Loc × String)) := do
  let s ← get
  -- Most calls have no pragma due, and leave the state as it is.
  if h : s.liftedNext < s.lifted.size then
    if s.lifted[s.liftedNext].1 ≤ s.pos then return ← takeLiftedCore
  return #[]

def dialect : P Dialect := return (← get).dialect

/-- Whether GNU-only syntax at the current token is allowed: in a GNU
dialect, under `__extension__`, or in a system header. -/
def gnuAllowed : P Bool := do
  let s ← get
  return s.dialect.gnu || s.ext || (← peekTok).sysHeader

/-- Report GNU-only syntax at the current token unless it is allowed. -/
def gnuOnly (what : String) : P Unit := do
  if !(← gnuAllowed) then
    report (← loc) "parse.gnu-extension"
      s!"{what} (a GNU extension) requires a gnu* dialect or '__extension__'"

end P

open P

/-! ## Classifying tokens -/

/-- Whether a token can start declaration specifiers. -/
def startsDeclSpec (t : TokKind) : P Bool := do
  match t with
  | .kw k =>
    return match k with
    | .typedef | .extern | .static | .threadLocal | .auto | .register | .constexpr
    | .void | .char | .short | .int | .long | .float | .double | .signed | .unsigned
    | .bool | .complex | .imaginary | .struct | .union | .enum | .const | .volatile
    | .restrict | .atomic | .inline | .noreturn | .alignas | .attribute | .typeof
    | .typeofStd | .typeofUnqual | .builtinVaList | .int128 | .int128T | .uint128T | .bitInt | .decimalFloat
    | .autoType => true
    | _ => false
  | .ident n => isTypedefName n
  | _ => return false

/-- Whether a token can start a type name (specifier-qualifier list). -/
def startsTypeName (t : TokKind) : P Bool := do
  match t with
  | .kw k =>
    return match k with
    | .void | .char | .short | .int | .long | .float | .double | .signed | .unsigned
    | .bool | .complex | .imaginary | .struct | .union | .enum | .const | .volatile
    | .restrict | .atomic | .alignas | .attribute | .typeof | .typeofStd | .typeofUnqual
    | .builtinVaList | .int128 | .int128T | .uint128T | .bitInt | .decimalFloat | .autoType => true
    | _ => false
  | .ident n => isTypedefName n
  | _ => return false

/-- Whether the next tokens are `[[`, which starts a C23 attribute
specifier. -/
def atStdAttr : P Bool := do
  -- The current token first: it is almost never `[`.
  match (← peek) with
  | .punct .lbracket => return (← dialect).std == .c23 && (← peekAt 1) == .punct .lbracket
  | _ => return false

def binaryPrec : TokKind → Option (Nat × BinaryOp)
  | .punct p =>
    match p with
    | .star => some (10, .mul) | .slash => some (10, .div) | .percent => some (10, .mod)
    | .plus => some (9, .add) | .minus => some (9, .sub)
    | .shl => some (8, .shl) | .shr => some (8, .shr)
    | .lt => some (7, .lt) | .gt => some (7, .gt) | .le => some (7, .le) | .ge => some (7, .ge)
    | .eqeq => some (6, .eq) | .ne => some (6, .ne)
    | .amp => some (5, .bitAnd) | .caret => some (4, .bitXor) | .pipe => some (3, .bitOr)
    | .ampamp => some (2, .logAnd) | .pipepipe => some (1, .logOr)
    | _ => none
  | _ => none

def assignOp : TokKind → Option AssignOp
  | .punct p =>
    match p with
    | .assign => some none
    | .mulAssign => some (some .mul) | .divAssign => some (some .div)
    | .modAssign => some (some .mod) | .addAssign => some (some .add)
    | .subAssign => some (some .sub) | .shlAssign => some (some .shl)
    | .shrAssign => some (some .shr) | .andAssign => some (some .bitAnd)
    | .xorAssign => some (some .bitXor) | .orAssign => some (some .bitOr)
    | _ => none
  | _ => none

/-- Concatenate adjacent string literals (translation phase 6, C11
6.4.5p5). Mixing two different non-empty prefixes is rejected. -/
def concatStrings (parts : Array (Loc × StrLit)) : P StrLit := do
  -- A single literal is returned as it is, without copying its elements.
  if h : parts.size = 1 then return parts[0].2
  let mut pfx := EncPrefix.none
  let mut elems : Array StrElem :=
    Array.mkEmpty (parts.foldl (fun n p => n + p.2.elems.size) 0)
  for (l, s) in parts do
    if s.pfx != .none then
      if pfx != .none && pfx != s.pfx then
        failAt l "parse.string-prefix-mismatch"
          "concatenation of string literals with different encoding prefixes"
      pfx := s.pfx
    elems := elems ++ s.elems
  return { pfx, elems }

/-- Whether a token can only start a declaration: a storage class,
a type-specifier or function-specifier keyword, `_Static_assert`,
`__extension__` or a pragma. (Qualifiers and typedef names are left out:
they also occur inside declarators and expressions.) -/
def startsOnlyDeclaration : TokKind → Bool
  | .kw k =>
    match k with
    | .typedef | .extern | .static | .threadLocal | .auto | .register | .constexpr
    | .void | .char | .short | .int | .long | .float | .double | .signed | .unsigned
    | .bool | .complex | .imaginary | .struct | .union | .enum | .inline | .noreturn
    | .staticAssert | .extension | .builtinVaList | .int128 | .int128T | .uint128T | .bitInt
    | .decimalFloat | .autoType => true
    | _ => false
  | .pragma _ => true
  | _ => false

/-- After an error in an item that started at token `start`: the number of
`{` it opened and did not close, and whether any bracket it opened (`(`,
`[` or `{`) is still open. -/
def openSince (start : Nat) : P (Nat × Bool) := do
  let s ← get
  let mut braces := 0
  let mut others := 0
  for i in [start:s.pos] do
    match s.toks[i]!.kind with
    | .punct .lbrace => braces := braces + 1
    | .punct .rbrace => braces := braces - 1
    | .punct .lparen | .punct .lbracket => others := others + 1
    | .punct .rparen | .punct .rbracket => others := others - 1
    | _ => pure ()
  return (braces, braces > 0 || others > 0)

/-- Where to resume after a syntax error inside the `(` or `[` at `openAt`
(the parenthesised header of a `for`, `if`, `while` or `switch`, or an
array declarator's brackets), at or after the current token: the index of
the `)` or `]` that closes it, and `true`; or, with `atSemi` (a clause of a
`for` header), of the first `;` at its own level, and `false`, if that
comes first. Brackets of every kind are matched, so that the search never
crosses a `)`, `]` or `}` that closes a bracket opened outside, which
gives none, as does a `;` at a level that cannot have one (but inside
braces, and at the `for` header's own level before the current token: the
clauses already read), or the end of the input: then what is inside cannot
be skipped. -/
def bracketEnd (openAt : Nat) (atSemi : Bool) : P (Option (Nat × Bool)) := do
  let s ← get
  -- The closers of the brackets open, innermost last, and how many of them
  -- are braces.
  let mut open_ : Array Punct := #[]
  let mut braces := 0
  for i in [openAt:s.toks.size] do
    match s.toks[i]!.kind with
    | .punct p =>
      match p with
      | .lparen => open_ := open_.push .rparen
      | .lbracket => open_ := open_.push .rbracket
      | .lbrace => open_ := open_.push .rbrace; braces := braces + 1
      | .rparen | .rbracket | .rbrace =>
        if open_.back? != some p then return none
        open_ := open_.pop
        if p == .rbrace then braces := braces - 1
        if open_.isEmpty then return if i ≥ s.pos then some (i, true) else none
      | .semi =>
        if braces == 0 && i ≥ s.pos then
          if atSemi && open_.size == 1 then return some (i, false) else return none
        else if braces == 0 && open_.size != 1 then return none
      | _ => pure ()
    | .eof => return none
    | _ => pure ()
  return none

/-- `x`, for what follows the `(` or `[` at `openAt` (`bracketEnd`); or,
after a syntax error in it, none, with the error recorded and the tokens
skipped up to and including the `)` or `]` that closes it (and `true`), or
with `atSemi` the `;` that ends a `for` clause, if that comes first (and
`false`). So the body of a `for`, `if`, `while` or `switch` with an error
in its header is parsed, as in GCC, and the rest of a `for` header is read
as its clauses, not as statements (`for (int i = ; i < 2; i++)` would
otherwise resume at `i < 2;` and then fail at `i++)`); and a declarator
with an error in its array bound still declares its name, as in GCC
(`int T[1 + ];`). The scopes opened inside are closed, but its
declarations stay (`rollback`). An error where the brackets cannot be
skipped ends the declaration or statement, as one elsewhere does. -/
def bracketedCore (openAt : Nat) (atSemi : Bool) (x : P α) : P (Option α × Bool) := do
  let m ← mark
  try
    let r ← x
    pure (some r, false)
  catch e =>
    match ← bracketEnd openAt atSemi with
    | some (stop, closes) =>
      modify fun s => { s with diags := s.diags.push e.diag }
      rollback m
      -- (A GNU spelling skipped is reported, as by GCC 14, which reports
      -- it in the tokens it skips, even after an `__extension__`.)
      while (← get).pos ≤ stop do advance
      pure (none, closes)
    | none => throw e

/-- `bracketedCore` up to the closing `)` or `]`. -/
def bracketed (openAt : Nat) (x : P α) : P (Option α) := do
  return (← bracketedCore openAt false x).1

/-- The operand that stands for a condition or controlling expression that
`bracketed` skipped (the unit has an error, so it is never used). -/
def skippedExpr (l : Loc) : Expr := .int l { value := 0, base := .decimal, unsigned := false, long := .none }

/-- The prototype-scope bindings of a function declarator: what a function
definition's body sees. -/
abbrev ParamScope := Array (String × Bool)

/-! ## The grammar -/

mutual

/-- The arguments of an attribute `name` (in the namespace `ns`, if any),
inside its parentheses: assignment expressions, but for GNU `assume`
(`__attribute__((assume (e)))`, `[[gnu::assume (e)]]`), whose arguments
GCC 14 parses as conditional expressions (`assume (x = 1)` is a syntax
error, "expected ')' before '=' token"; `assume ((x = 1))` is accepted;
#520). -/
partial def attrExprList (ns : Option String) (name : String) : P (Array Expr) := do
  if normAttrName name == "assume" && (ns.isNone || ns == some "gnu" || ns == some "__gnu__") then
    let mut es := #[← condExpr]
    while (← tryPunct .comma) do
      es := es.push (← condExpr)
    return es
  exprList

/-- Balanced tokens up to (not including) the closing `)` of a C23
attribute argument clause. -/
partial def balancedTokens : P (Array TokKind) := do
  let mut out := #[]
  -- The closing delimiters expected, innermost last.
  let mut closers : Array Punct := #[]
  repeat
    let t ← peek
    match t with
    | .eof => fail "parse.expected" "unterminated attribute argument list"
    | .punct p@(.rparen) | .punct p@(.rbracket) | .punct p@(.rbrace) =>
      match closers.back? with
      | none => break
      | some c =>
        if c != p then
          fail "parse.expected" s!"expected '{c.spelling}' in attribute arguments, found '{p.spelling}'"
        closers := closers.pop
    | .punct .lparen => closers := closers.push .rparen
    | .punct .lbracket => closers := closers.push .rbracket
    | .punct .lbrace => closers := closers.push .rbrace
    | _ => pure ()
    out := out.push t
    advance
  if closers.isEmpty then return out
  fail "parse.expected" "unbalanced attribute arguments"

/-- `[[ attribute-list ]]` (C23 6.7.12.1). -/
partial def stdAttrSpec : P (Array Attribute) := do
  let spec ← loc
  expectPunct .lbracket; expectPunct .lbracket
  let mut attrs := #[]
  -- Entries are separated by commas; empty entries are allowed.
  let mut needSep := false
  repeat
    if (← isPunct .rbracket) then break
    if (← tryPunct .comma) then
      needSep := false
      continue
    if needSep then
      fail "parse.expected" s!"expected ',' or ']]' after an attribute, found {describe (← peek)}"
    let l ← loc
    let name ← attrName
    let (ns, name) ← do
      if (← tryPunct .coloncolon) then
        let n2 ← attrName
        pure (some name, n2)
      else pure (none, name)
    let args ← do
      if (← tryPunct .lparen) then
        -- Standard attributes with string arguments, and `gnu::` attributes,
        -- take expressions; anything else is kept as tokens.
        let known := ns == some "gnu" || ns == some "__gnu__" ||
          (ns.isNone && (normAttrName name == "deprecated" || normAttrName name == "nodiscard"))
        let a ← if known then do
            let es ← if (← isPunct .rparen) then pure #[] else nest (attrExprList ns name)
            pure (AttrArgs.exprs es)
          else pure (AttrArgs.tokens (← balancedTokens))
        expectPunct .rparen
        pure a
      else pure .none
    attrs := attrs.push (.mk (← fin l) ns name args true)
    needSep := true
  expectPunct .rbracket; expectPunct .rbracket
  logSpecifier (← fin spec)
  return attrs

/-- A sequence of C23 attribute specifiers `[[...]] [[...]]...`, possibly
empty. -/
partial def stdAttrSeq : P (Array Attribute) := do
  let mut out := #[]
  while (← atStdAttr) do out := out ++ (← stdAttrSpec)
  return out

/-- An attribute name: an identifier or a keyword. -/
partial def attrName : P String := do
  let t ← peekTok
  match t.kind with
  | .ident n => advance; return n
  | .kw k =>
    advance
    -- Keyword attribute names (`const`, `__const__`, ...) are kept under the
    -- keyword's canonical spelling.
    return k.spelling
  | k => fail "parse.expected" s!"expected attribute name, found {describe k}"

/-- `__attribute__((...))`, possibly repeated, and `[[...]]` in C23 unless
`gnuOnly`. -/
partial def attributes (gnuOnly : Bool := false) : P (Array Attribute) := do
  let mut out := #[]
  repeat
    if (← isKw .attribute) then
      let spec ← loc
      advance
      expectPunct .lparen "after '__attribute__'"
      expectPunct .lparen "after '__attribute__('"
      let mut needSep := false
      repeat
        if (← isPunct .rparen) then break
        if (← tryPunct .comma) then
          needSep := false
          continue
        if needSep then
          fail "parse.expected" s!"expected ',' or '))' after an attribute, found {describe (← peek)}"
        let l ← loc
        let name ← attrName
        let args ← do
          if (← tryPunct .lparen) then
            let es ← if (← isPunct .rparen) then pure #[] else nest (attrExprList none name)
            expectPunct .rparen
            pure (AttrArgs.exprs es)
          else pure .none
        out := out.push (.mk (← fin l) none name args false)
        needSep := true
      expectPunct .rparen; expectPunct .rparen
      logSpecifier (← fin spec)
    else if !gnuOnly && (← atStdAttr) then
      out := out ++ (← stdAttrSpec)
    else break
  return out

/-- One or more adjacent string-literal tokens, concatenated: the grammar
requires a literal here, not an expression. -/
partial def stringLiteral (what : String) : P StrLit := do
  let mut parts := #[]
  repeat
    let t ← peekTok
    match t.kind with
    | .str s => parts := parts.push ((← loc), s); advance
    | _ => break
  if parts.isEmpty then
    fail "parse.expected" s!"expected a string literal {what}, found {describe (← peek)}"
  concatStrings parts

-- Expressions

partial def primary : P Expr := do
  let t ← peekTok
  let l ← loc
  match t.kind with
  | .ident n =>
    if (← isTypedefName n) then
      fail "parse.unexpected-type" s!"unexpected type name '{n}'; expected an expression"
    advance; return .ident l n
  | .int v => advance; return .int l v
  | .float v => advance; return .float l v
  | .char v => advance; return .char l v
  | .str _ =>
    let s ← stringLiteral ""
    return .string (← fin l) s
  | .kw .true => advance; return .bool l true
  | .kw .false => advance; return .bool l false
  | .kw .nullptr => advance; return .nullptr l
  | .punct .lparen =>
    if (← peekAt 1) == .punct .lbrace then
      -- GNU statement expression.
      gnuOnly "a statement expression"
      advance
      let body ← compound
      expectPunct .rparen "to close the statement expression"
      return .stmtExpr (← fin l) body
    advance
    let e ← nest expr
    expectPunct .rparen
    return .paren (← fin l) e
  | .kw .generic => nest do
    advance
    expectPunct .lparen "after '_Generic'"
    let ctrl ← assignExpr
    -- At least one association (C11 6.5.1.1).
    expectPunct .comma "after the controlling expression of '_Generic'"
    let mut assocs := #[]
    repeat
      let al ← loc
      let ty ← if (← tryKw .default) then pure none else some <$> typeName
      expectPunct .colon "in generic association"
      let e ← assignExpr
      assocs := assocs.push (.mk (← fin al) ty e)
      if !(← tryPunct .comma) then break
    expectPunct .rparen
    return .generic (← fin l) ctrl assocs
  | .kw .builtinVaArg => nest do
    advance
    expectPunct .lparen
    let ap ← assignExpr
    expectPunct .comma
    let ty ← typeName
    expectPunct .rparen
    return .vaArg (← fin l) ap ty
  | .kw .builtinOffsetof => nest do
    advance
    expectPunct .lparen
    let ty ← typeName
    expectPunct .comma
    let (fl, f) ← expectIdent "in '__builtin_offsetof'"
    let mut path := #[Designator.field fl f]
    repeat
      let dl ← loc
      if (← tryPunct .dot) then
        let (_, n) ← expectIdent "after '.'"
        path := path.push (.field (← fin dl) n)
      else if (← tryPunct .lbracket) then
        let e ← expr
        expectPunct .rbracket
        path := path.push (.index (← fin dl) e)
      else break
    expectPunct .rparen
    return .offsetof (← fin l) ty path
  | .kw .builtinTypesCompatibleP => nest do
    advance
    expectPunct .lparen
    let t1 ← typeName
    expectPunct .comma
    let t2 ← typeName
    expectPunct .rparen
    return .typesCompatible (← fin l) t1 t2
  | k => fail "parse.expected-expression" s!"expected an expression, found {describe k}"

/-- The postfix operator applied to `e` at the current token, if there is
one: the expression it makes and the relative height of its operand
(`postfixOps`). -/
partial def postfixOp (e : Expr) : P (Option (Expr × Nat)) := do
  -- The location only at a postfix operator (`loc` in each arm): it is a
  -- new object.
  match (← peek) with
  | .punct .lbracket =>
    let l ← loc
    advance
    let (i, hi) ← measured (nest expr)
    expectPunct .rbracket
    return some (Expr.index (← span e.loc l) e i, hi)
  | .punct .lparen =>
    let l ← loc
    advance
    let (args, ha) ← if (← isPunct .rparen) then pure (#[], 0) else measured (nest exprList)
    expectPunct .rparen "to close the argument list"
    return some (.call (← span e.loc l) e args, ha)
  | .punct .dot =>
    let l ← loc
    advance
    let (_, n) ← expectIdent "after '.'"
    return some (.member (← span e.loc l) e n, 0)
  | .punct .arrow =>
    let l ← loc
    advance
    let (_, n) ← expectIdent "after '->'"
    return some (.arrow (← span e.loc l) e n, 0)
  | .punct .inc => let l ← loc; advance; return some (.postInc (← span e.loc l) e, 0)
  | .punct .dec => let l ← loc; advance; return some (.postDec (← span e.loc l) e, 0)
  | _ => return none

/-- Postfix operators applied to `e0`, whose relative height is `h0` (see
`measured`). The chain is built iteratively; its height counts towards the
nesting bound. -/
partial def postfixOps (e0 : Expr) (h0 : Nat) : P Expr := do
  let mut e := e0
  let mut h := h0
  repeat
    match ← postfixOp e with
    | some (x, hx) =>
      h := max h hx + 1
      chainHeight h "expression"
      e := x
    | none => break
  return e

/-- After `(` type-name `)` at `l`, with `{` next: a compound literal and the
postfix operators applied to it. `h` is the relative height of the type
name. -/
partial def compoundLitOps (l : Loc) (ty : TypeName) (h : Nat) : P Expr := do
  let b ← loc
  let (init, hi) ← measured initList
  let b ← fin b
  postfixOps (.compoundLit (← fin l) ty init b) (max h hi + 1)

/-- A postfix expression. A parenthesised type name here starts a compound
literal (for example the operand of prefix `++`); a cast is not a postfix
expression. -/
partial def postfixExpr : P Expr := do
  if (← isPunct .lparen) && (← startsTypeName (← peekAt 1)) then
    let l ← loc
    advance
    let (ty, h) ← measured typeName
    expectPunct .rparen
    if !(← isPunct .lbrace) then
      failAt l "parse.expected"
        "a cast expression is not allowed here; expected '{' of a compound literal"
    return ← compoundLitOps l ty h
  let (e, h) ← measured primary
  postfixOps e h

/-- The operand of `sizeof`, `_Alignof` and the like when it may be a
parenthesised type name: returns `.inl ty` for `(type-name)` not followed by
`{`, and otherwise parses a unary expression. -/
partial def typeOrUnary : P (Sum TypeName Expr) := do
  if (← isPunct .lparen) && (← startsTypeName (← peekAt 1)) then
    let l ← loc
    advance
    let (ty, h) ← measured typeName
    expectPunct .rparen
    if (← isPunct .lbrace) then
      return .inr (← compoundLitOps l ty h)
    return .inl ty
  return .inr (← nest unary)

partial def unary : P Expr := do
  -- The location only at a unary operator (`loc` in each arm): it is a
  -- new object.
  match (← peek) with
  | .punct .inc => let l ← loc; advance; let x ← nest unary; return .unary (← fin l) .preInc x
  | .punct .dec => let l ← loc; advance; let x ← nest unary; return .unary (← fin l) .preDec x
  | .punct .amp => let l ← loc; advance; let x ← nest castExpr; return .unary (← fin l) .addrOf x
  | .punct .star => let l ← loc; advance; let x ← nest castExpr; return .unary (← fin l) .deref x
  | .punct .plus => let l ← loc; advance; let x ← nest castExpr; return .unary (← fin l) .plus x
  | .punct .minus => let l ← loc; advance; let x ← nest castExpr; return .unary (← fin l) .neg x
  | .punct .tilde => let l ← loc; advance; let x ← nest castExpr; return .unary (← fin l) .bitNot x
  | .punct .bang => let l ← loc; advance; let x ← nest castExpr; return .unary (← fin l) .lognot x
  | .punct .ampamp =>
    let l ← loc
    gnuOnly "taking the address of a label ('&&label')"
    advance
    let (_, n) ← expectIdent "after '&&'"
    return .labelAddr (← fin l) n
  | .kw .sizeof =>
    let l ← loc
    advance
    match ← typeOrUnary with
    | .inl ty => return .sizeofType (← fin l) ty
    | .inr e => return .sizeofExpr (← fin l) e
  | .kw .alignof =>
    let l ← loc
    advance
    expectPunct .lparen "after '_Alignof'"
    let ty ← typeName
    expectPunct .rparen
    return .alignofType (← fin l) false ty
  | .kw .gnuAlignof =>
    let l ← loc
    advance
    match ← typeOrUnary with
    | .inl ty => return .alignofType (← fin l) true ty
    | .inr e => return .alignofExpr (← fin l) e
  | .kw .extension => let l ← loc; advance; let x ← withExt (nest castExpr); return .extension (← fin l) x
  | .kw .real => let l ← loc; advance; let x ← nest castExpr; return .realImag (← fin l) false x
  | .kw .imag => let l ← loc; advance; let x ← nest castExpr; return .realImag (← fin l) true x
  | _ => postfixExpr

partial def castExpr : P Expr := do
  if (← isPunct .lparen) && (← startsTypeName (← peekAt 1)) then
    let l ← loc
    advance
    let (ty, h) ← measured typeName
    expectPunct .rparen
    if (← isPunct .lbrace) then
      compoundLitOps l ty h
    else
      let x ← nest castExpr
      return .cast (← fin l) ty x
  else unary

/-- Precedence climbing for binary operators of precedence at least
`minPrec`. Left-associative chains are built iteratively; their height
counts towards the nesting bound. -/
partial def binary (minPrec : Nat) : P Expr := do
  let (lhs0, h0) ← measured castExpr
  let mut lhs := lhs0
  let mut h := h0
  repeat
    let t ← peek
    match binaryPrec t with
    | some (prec, op) =>
      if prec < minPrec then break
      let l ← loc
      advance
      let (rhs, hr) ← measured (nest (binary (prec + 1)))
      h := max h hr + 1
      chainHeight h "expression"
      lhs := .binary (← span lhs.loc l) op lhs rhs
    | none => break
  return lhs

partial def condExpr : P Expr := do
  let c ← binary 1
  if (← isPunct .question) then
    let l ← loc
    advance
    if (← isPunct .colon) then
      fail "unsupported.gnu-conditional" "the GNU conditional with an omitted middle operand ('a ?: b') is not supported"
    let t ← nest expr
    expectPunct .colon "in conditional expression"
    let e ← nest condExpr
    return .cond (← span c.loc l) c t e
  return c

partial def assignExpr : P Expr := do
  let start := (← get).pos
  let lhs ← condExpr
  match assignOp (← peek) with
  | some op =>
    let l ← loc
    -- The left operand is a unary expression (C11 6.5.16): a binary,
    -- conditional or cast expression there must be parenthesised.
    let isUnary := match lhs with
      | .binary .. | .cond .. | .cast .. => false
      | _ => true
    if !isUnary && !(← parenthesisedFrom start) then
      fail "parse.assignment-operand"
        "the left operand of an assignment must be a unary expression (parenthesise it)"
    advance
    let rhs ← nest assignExpr
    return .assign (← span lhs.loc l) op lhs rhs
  | none => return lhs

/-- Whether the tokens from `start` to the current position are one
parenthesised group. -/
partial def parenthesisedFrom (start : Nat) : P Bool := do
  let s ← get
  if s.toks[start]?.map (·.kind) != some (.punct .lparen) then return false
  let mut level := 0
  let mut i := start
  while i < s.pos do
    match s.toks[i]!.kind with
    | .punct .lparen => level := level + 1
    | .punct .rparen =>
      level := level - 1
      if level == 0 then return i + 1 == s.pos
    | _ => pure ()
    i := i + 1
  return false

/-- An expression, with comma operators. The chain is built iteratively; its
height counts towards the nesting bound. -/
partial def expr : P Expr := do
  let (e0, h0) ← measured assignExpr
  let mut e := e0
  let mut h := h0
  repeat
    if (← isPunct .comma) then
      let l ← loc
      advance
      let (r, hr) ← measured assignExpr
      h := max h hr + 1
      chainHeight h "expression"
      e := .comma (← span e.loc l) e r
    else break
  return e

partial def exprList : P (Array Expr) := do
  let mut es := #[← assignExpr]
  while (← tryPunct .comma) do
    es := es.push (← assignExpr)
  return es

partial def constExpr : P Expr := condExpr

-- Initialisers

partial def initList : P (Array InitItem) := nest do
  let l ← loc
  expectPunct .lbrace
  let mut items := #[]
  repeat
    if (← isPunct .rbrace) then break
    let mut ds : Array Designator := #[]
    repeat
      let dl ← loc
      if (← tryPunct .dot) then
        let (_, n) ← expectIdent "after '.' in designator"
        ds := ds.push (.field (← fin dl) n)
      else if (← tryPunct .lbracket) then
        let lo ← constExpr
        if (← isPunct .ellipsis) then
          gnuOnly "a range designator"
          advance
          let hi ← constExpr
          expectPunct .rbracket
          ds := ds.push (.range (← fin dl) lo hi)
        else
          expectPunct .rbracket
          ds := ds.push (.index (← fin dl) lo)
      else break
    if !ds.isEmpty then expectPunct .assign "after designator"
    let init ← nest initializer
    items := items.push (.mk ds init)
    if !(← tryPunct .comma) then break
  expectPunct .rbrace "to close the initializer list"
  if items.isEmpty && !((← gnuAllowed) || (← dialect).std == .c23) then
    report l "parse.empty-initializer" "empty initializer braces require C23 or a GNU dialect"
  return items

partial def initializer : P Initializer := do
  if (← isPunct .lbrace) then
    let l ← loc
    let items ← initList
    return .list (← fin l) items
  return .expr (← assignExpr)

-- Declarations

/-- The attributes after `struct`, `union` or `enum` (`what`), and whether
they start with a standard attribute specifier (`[[...]]`, even an empty
one). As in GCC 14 and 15, standard attributes come first: `[[` after
`__attribute__((...))` there is an error (GCC: "expected '{'"). -/
partial def tagAttributes (what : String) : P (Array Attribute × Bool) := do
  if !(← atStdAttr) then
    let attrs ← attributes (gnuOnly := true)
    if (← atStdAttr) then
      fail "parse.expected"
        s!"expected a tag or '\{' after '{what} __attribute__((...))', found '[[': standard attributes come first"
    return (attrs, false)
  let mut attrs := #[]
  while (← atStdAttr) do attrs := attrs ++ (← stdAttrSpec)
  let gnu ← attributes (gnuOnly := true)
  if (← atStdAttr) then
    fail "parse.expected"
      s!"expected a tag or '\{' after '{what} __attribute__((...))', found '[[': standard attributes come first"
  return (attrs ++ gnu, true)

/-- After `struct`, `union` or `enum` (`what`) with standard attributes, a
tag and no member or enumerator list: C23 (6.7.2.1, 6.7.2.3) allows these attributes
only in a declaration of the tag alone, `struct [[...]] S;`, so a `;` must
follow (GCC 14 and 15 reject `struct [[gnu::may_alias]] S *p;`, "expected
';'", in every dialect, #565). `__attribute__((...))` there is not so
restricted. The error is reported and the parse goes on. -/
partial def tagOnlyDeclaration (what : String) : P Unit := do
  if !(← isPunct .semi) then
    let list := if what == "enum" then "an enumerator list" else "a member list"
    report (← loc) "parse.expected"
      s!"expected ';' after '{what} [[...]] T' without {list}: standard attributes there declare the tag alone (C23 6.7.2.1, 6.7.2.3), found {describe (← peek)}"

/-- A structure or union specifier after its keyword, at `kw`. -/
partial def structSpec (isUnion : Bool) (kw : Loc) : P StructSpec := nest do
  let mut close := kw
  let what := if isUnion then "union" else "struct"
  let (attrs, std) ← tagAttributes what
  let tag ← match ← peek with
    | .ident n => advance; pure (some n)
    | _ => pure none
  let members ← do
    if (← isPunct .lbrace) then
      advance
      let mut ms := #[]
      repeat
        for (pl, text) in ← takeLifted do ms := ms.push (.pragma pl text)
        match ← peek with
        | .punct .rbrace => break
        | .eof => fail "parse.expected" "expected '}' to close the member list"
        | .punct .semi =>
          -- An extra ';' in a member list (GNU).
          gnuOnly "an extra ';' in a member list"
          advance
        | .pragma text =>
          -- GCC accepts pragmas between member declarations.
          let pl ← loc
          advance
          ms := ms.push (.pragma pl text)
        | .kw .staticAssert =>
          let sl ← loc
          let (c, m) ← staticAssertBody
          ms := ms.push (.staticAssert (← fin sl) c m)
        | .kw .extension =>
          -- `__extension__` (possibly repeated) before a member declaration
          -- or a static assertion, which starts at it.
          let first := (← loc).first
          while (← isKw .extension) do advance
          ms := ms.push ((← withExt structMember).startAt first)
        | _ => ms := ms.push (← structMember)
      if ms.isEmpty then gnuOnly "an empty member list"
      close ← loc
      expectPunct .rbrace
      pure (some ms)
    else pure none
  if tag.isNone && members.isNone then
    fail "parse.expected" s!"expected a tag or '\{' after '{what}'"
  if std && members.isNone then tagOnlyDeclaration what
  -- Attributes after the closing brace apply to the type; they are kept
  -- apart from the leading ones, as their arguments may see the members'
  -- enumerators.
  let trailing ← if members.isSome then attributes else pure #[]
  return .mk isUnion attrs tag members trailing close

/-- A member declaration or a static assertion, in a member list. -/
partial def structMember : P StructMember := do
  let fl ← loc
  if (← isKw .staticAssert) then
    let (c, m) ← staticAssertBody
    return .staticAssert (← fin fl) c m
  let specs ← declSpecs false
  if specs.isEmpty then
    fail "parse.expected" s!"expected member declaration, found {describe (← peek)}"
  let mut decls := #[]
  if !(← isPunct .semi) then
    repeat
      let dl ← loc
      let d ← if (← isPunct .colon) then pure none else some <$> declarator false
      let w ← if (← tryPunct .colon) then some <$> constExpr else pure none
      -- GNU attributes only, as after an init-declarator (#389).
      let a ← attributes (gnuOnly := true)
      decls := decls.push (.mk (← fin dl) d w a)
      if !(← tryPunct .comma) then break
  expectPunct .semi "after member declaration"
  return .field (← fin fl) specs decls

/-- An enum specifier after its keyword, at `kw`. -/
partial def enumSpec (kw : Loc) : P EnumSpec := nest do
  let mut close := kw
  let (attrs, std) ← tagAttributes "enum"
  let tag ← match ← peek with
    | .ident n => advance; pure (some n)
    | _ => pure none
  -- A colon after the tag starts a fixed underlying type only if a type
  -- name follows: in a member declaration it can be a bit-field width.
  let underlying ← do
    if (← dialect).std == .c23 && (← isPunct .colon) && (← startsTypeName (← peekAt 1)) then
      advance
      some <$> typeName (abstractOnly := true)
    else pure none
  let enumerators ← do
    if (← isPunct .lbrace) then
      advance
      -- At least one enumerator, then an optional trailing comma.
      let mut es := #[]
      repeat
        let (l, n) ← expectIdent "in enumerator list"
        if gccBuiltinKeywords.contains n then
          fail "parse.expected" s!"expected an enumerator, found '{n}', a keyword in GCC"
        let a ← attributes
        let v ← if (← tryPunct .assign) then some <$> constExpr else pure none
        declareName n false
        es := es.push (.mk (← fin l) n a v)
        if !(← tryPunct .comma) then break
        if (← isPunct .rbrace) then break
      close ← loc
      expectPunct .rbrace "to close the enumerator list"
      pure (some es)
    else pure none
  if tag.isNone && enumerators.isNone then
    fail "parse.expected" "expected a tag or '{' after 'enum'"
  if std && enumerators.isNone then tagOnlyDeclaration "enum"
  let trailing ← if enumerators.isSome then attributes else pure #[]
  return .mk attrs tag underlying enumerators trailing close

partial def staticAssertBody : P (Expr × Option (Loc × StrLit)) := do
  advance  -- `_Static_assert`
  expectPunct .lparen "after '_Static_assert'"
  let c ← constExpr
  let msg ← do
    if (← tryPunct .comma) then
      let ml ← loc
      let m ← stringLiteral "as the static assertion message"
      pure (some (← fin ml, m))
    else
      if (← dialect).std != .c23 then
        report (← loc) "parse.static-assert-message"
          "'_Static_assert' without a message requires C23"
      pure none
  expectPunct .rparen
  expectPunct .semi "after '_Static_assert'"
  return (c, msg)

/-- Declaration specifiers. With `allowStorage = false`, only a
specifier-qualifier list (C11 6.7.2.1) is accepted. -/
partial def declSpecs (allowStorage : Bool) : P (Array DeclSpec) := do
  let mut specs : Array DeclSpec := #[]
  let mut sawType := false
  repeat
    let t ← peekTok
    -- The location only at a specifier (`loc` in each arm): it is a new
    -- object, and the token that ends the specifiers is not one.
    let storage (s : StorageClass) : P (Array DeclSpec) := do
      let l ← loc
      if !allowStorage then
        fail "parse.storage-class" "storage-class specifier not allowed here"
      advance
      return specs.push (.storage l s)
    let base (b : BaseTypeSpec) : P (Array DeclSpec) := do
      let l ← loc
      advance
      return specs.push (.type (.base l b))
    match t.kind with
    | .kw k =>
      match k with
      | .typedef => specs ← storage .typedef
      | .extern => specs ← storage .extern
      | .static => specs ← storage .static
      | .threadLocal => specs ← storage .threadLocal
      | .auto => specs ← storage .auto
      | .register => specs ← storage .register
      | .constexpr => specs ← storage .constexpr
      | .void => specs ← base .void; sawType := true
      | .char => specs ← base .char; sawType := true
      | .short => specs ← base .short; sawType := true
      | .int => specs ← base .int; sawType := true
      | .long => specs ← base .long; sawType := true
      | .float => specs ← base .float; sawType := true
      | .double => specs ← base .double; sawType := true
      | .signed => specs ← base .signed; sawType := true
      | .unsigned => specs ← base .unsigned; sawType := true
      | .bool => specs ← base .bool; sawType := true
      | .complex => specs ← base .complex; sawType := true
      | .imaginary => specs ← base .imaginary; sawType := true
      | .builtinVaList => specs ← base .builtinVaList; sawType := true
      | .int128 => specs ← base .int128; sawType := true
      | .int128T => specs ← base .int128T; sawType := true
      | .uint128T => specs ← base .uint128T; sawType := true
      | .bitInt =>
        specs ← base .bitInt; sawType := true
        -- `_BitInt ( N )` (C23 6.7.2): the width is read, so that the
        -- elaborator can reject the type, and dropped.
        if ← tryPunct .lparen then
          let _ ← constExpr
          expectPunct .rparen
      | .decimalFloat => specs ← base .decimalFloat; sawType := true
      | .autoType => specs ← base .autoType; sawType := true
      | .struct =>
        let l ← loc
        advance
        let ss ← structSpec false l
        specs := specs.push (.type (.struct (← fin l) ss)); sawType := true
      | .union =>
        let l ← loc
        advance
        let ss ← structSpec true l
        specs := specs.push (.type (.struct (← fin l) ss)); sawType := true
      | .enum =>
        let l ← loc
        advance
        let es ← enumSpec l
        specs := specs.push (.type (.enum (← fin l) es)); sawType := true
      | .typeof | .typeofStd | .typeofUnqual =>
        let l ← loc
        advance
        let unqual := k == .typeofUnqual
        let std := k != .typeof
        expectPunct .lparen "after 'typeof'"
        if (← startsTypeName (← peek)) then
          let ty ← typeName
          expectPunct .rparen
          specs := specs.push (.type (.typeofType (← fin l) unqual std ty))
        else
          let e ← nest expr
          expectPunct .rparen
          specs := specs.push (.type (.typeofExpr (← fin l) unqual std e))
        sawType := true
      | .atomic =>
        let l ← loc
        advance
        if (← isPunct .lparen) then
          advance
          let ty ← typeName
          expectPunct .rparen
          specs := specs.push (.type (.atomic (← fin l) ty)); sawType := true
        else specs := specs.push (.qual l .atomic)
      | .const => let l ← loc; advance; specs := specs.push (.qual l .const)
      | .volatile => let l ← loc; advance; specs := specs.push (.qual l .volatile)
      | .restrict => let l ← loc; advance; specs := specs.push (.qual l .restrict)
      | .inline => let l ← loc; advance; specs := specs.push (.func l .inline)
      | .noreturn => let l ← loc; advance; specs := specs.push (.func l .noreturn)
      | .alignas =>
        let l ← loc
        advance
        expectPunct .lparen "after '_Alignas'"
        if (← startsTypeName (← peek)) then
          let ty ← typeName
          expectPunct .rparen
          specs := specs.push (.alignasType (← fin l) ty)
        else
          let e ← constExpr
          expectPunct .rparen
          specs := specs.push (.alignasExpr (← fin l) e)
      | .attribute =>
        for a in ← attributes do specs := specs.push (.attr a)
      | .extension => advance
      | _ => break
    | .ident n =>
      if !sawType && (← isTypedefName n) then
        let l ← loc
        advance
        specs := specs.push (.type (.typedefName l n))
        sawType := true
      else break
    | .punct .lbracket =>
      if (← atStdAttr) then
        for a in ← stdAttrSpec do specs := specs.push (.attr a)
      else break
    | _ => break
  return specs

/-- Type qualifiers and GNU attributes after `*` or inside `[ ]`. -/
partial def qualifiers : P (Array TypeQual × Array Attribute) := do
  let mut qs := #[]
  let mut as := #[]
  repeat
    match ← peek with
    | .kw .const => advance; qs := qs.push .const
    | .kw .volatile => advance; qs := qs.push .volatile
    | .kw .restrict => advance; qs := qs.push .restrict
    | .kw .atomic => advance; qs := qs.push .atomic
    | .kw .attribute => as := as ++ (← attributes (gnuOnly := true))
    | _ => break
  return (qs, as)

/-- The offset, from the current token, of the first token after the
attribute specifiers (GNU, and C23 in C23 mode, but with `gnuOnly`) that
start at offset `k`.
Unbalanced or unterminated groups stop the scan where they start. -/
partial def skipAttrsAt (k : Nat) (gnuOnly : Bool := false) : P Nat := do
  let c23 := (← dialect).std == .c23 && !gnuOnly
  let mut k := k
  repeat
    let t ← peekAt k
    let gnu := t == .kw .attribute && (← peekAt (k + 1)) == .punct .lparen
    let std := c23 && t == .punct .lbracket && (← peekAt (k + 1)) == .punct .lbracket
    if !(gnu || std) then break
    -- The balanced group after `__attribute__`, or the `[[...]]` group.
    let mut i := if gnu then k + 1 else k
    let mut level := 0
    let mut closed := false
    repeat
      match ← peekAt i with
      | .eof => break
      | .punct .lparen | .punct .lbracket | .punct .lbrace => level := level + 1
      | .punct .rparen | .punct .rbracket | .punct .rbrace =>
        level := level - 1
        if level == 0 then
          closed := true
          break
      | _ => pure ()
      i := i + 1
    if !closed then break
    k := i + 1
  return k

/-- Whether `(` at the current position starts a parameter list of an
abstract function declarator (rather than a parenthesised declarator).
Attributes after the `(` are looked past: they can start either. GNU
attributes alone are an empty parameter list (`Params.empty`): GCC 14
takes `int (__attribute__((unused)))` as `int ()`, a function type
(#548). -/
partial def parenStartsParams : P Bool := do
  let k ← skipAttrsAt 1
  let t ← peekAt k
  if k == 1 && (t == .punct .rparen || t == .punct .ellipsis) then return true
  if t == .punct .rparen && (← skipAttrsAt 1 (gnuOnly := true)) == k then return true
  startsDeclSpec t

/-- A declarator. With `abstractOk`, the name may be absent. -/
partial def declarator (abstractOk : Bool) : P Declarator :=
  return (← declaratorScope abstractOk).1

/-- A declarator, with the prototype scope of the function declarator that
applies directly to its name (the one `definitionParams` selects), if any:
the scope a function definition's body sees. -/
partial def declaratorScope (abstractOk : Bool) : P (Declarator × Option ParamScope) := nest do
  let mut ptrs := #[]
  repeat
    -- The location only at a `*`: it is a new object.
    if !(← isPunct .star) then break
    let l ← loc
    advance
    -- C23 attributes directly after the `*` (C23 6.7.6.1).
    let std ← stdAttrSeq
    let (qs, as) ← qualifiers
    ptrs := ptrs.push (.mk (← fin l) qs (std ++ as))
  let (direct, scope) ← directDeclarator abstractOk
  return (.mk ptrs direct, scope)

partial def directDeclarator (abstractOk : Bool) : P (DirectDecl × Option ParamScope) := do
  let l ← loc
  let ((d0, scope0), h0) ← measured do
    match ← peek with
    | .ident n =>
      -- (A builtin that GCC parses as a keyword, #477.)
      if gccBuiltinKeywords.contains n then
        fail "parse.expected" s!"expected a declarator, found '{n}', a keyword in GCC"
      advance
      let as ← stdAttrSeq
      pure (DirectDecl.name (← fin l) n as, none)
    | .punct .lparen =>
      if abstractOk && (← parenStartsParams) then pure (.abstract, none)
      else
        advance
        -- GNU attributes only: C23 ones cannot follow the `(` (GCC 14
        -- rejects `int ([[gnu::unused]] g);`, #389).
        let as ← attributes (gnuOnly := true)
        let (inner, scope) ← declaratorScope abstractOk
        expectPunct .rparen "to close the declarator"
        pure (.paren (← fin l) as inner, scope)
    | t =>
      if abstractOk then pure (.abstract, none)
      else fail "parse.expected" s!"expected a declarator, found {describe t}"
  let mut d := d0
  let mut scope := scope0
  let mut h := h0
  repeat
    let sl ← loc
    if (← isPunct .lbracket) && !(← atStdAttr) then
      advance
      let openAt := (← get).pos - 1
      let inside ← bracketed openAt do
        let isStatic1 ← tryKw .static
        let (qs, _) ← qualifiers
        let isStatic ← if isStatic1 then pure true else tryKw .static
        let (size, hs) ← measured do
          if (← isPunct .star) && (← peekAt 1) == .punct .rbracket then
            let l ← loc; advance; pure (ArraySize.star l)
          else if (← isPunct .rbracket) then pure .none
          else pure (.expr (← assignExpr))
        -- Both productions with `static` require a size (C11 6.7.6.2p1).
        if isStatic then
          match size with
          | .expr _ => pure ()
          | _ => failAt sl "parse.expected" "'static' in an array declarator requires a size"
        expectPunct .rbracket "to close the array declarator"
        pure (isStatic, qs, size, hs)
      let (isStatic, qs, size, hs) := inside.getD (false, #[], .none, 0)
      let as ← stdAttrSeq
      d := .array (← span (d.loc?.getD sl) sl) d qs isStatic size as
      h := max h hs + 1
    else if (← isPunct .lparen) then
      advance
      pushScope
      let (ps, hp) ← measured params
      let bindings ← popScopeGet
      -- The prototype scope of the declarator that applies directly to the
      -- name: if this declares a function definition, its body sees it.
      if let .name .. := stripParens d then scope := some bindings
      expectPunct .rparen "to close the parameter list"
      let as ← stdAttrSeq
      d := .func (← span (d.loc?.getD sl) sl) d ps as
      h := max h hp + 1
    else break
    chainHeight h "declarator"
  return (d, scope)

/-- A parameter list, after `(`. Runs inside the prototype scope. -/
partial def params : P Params := do
  if (← isPunct .rparen) then return .empty #[]
  -- GNU attributes alone: `()` in GCC 14, which ignores them (#548;
  -- `int f (__attribute__((unused)));` declares `int f ()`).
  if (← isKw .attribute) then
    if (← peekAt (← skipAttrsAt 0 (gnuOnly := true))) == .punct .rparen then
      return .empty (← attributes (gnuOnly := true))
  if (← isPunct .ellipsis) then
    -- Before C23 a GNU extension, which GCC 14 accepts in every dialect
    -- (`-pedantic` warns): an error in the ISO dialects, as
    -- `-pedantic-errors` makes it (#389).
    if (← dialect).std != .c23 && !(← gnuAllowed) then
      report (← loc) "parse.variadic-without-named"
        "a variadic function needs a named parameter before '...' (before C23; a GNU extension)"
    advance
    return .prototype #[] true
  -- A K&R identifier list.
  if let .ident n := ← peek then
    if !(← isTypedefName n) then
      let next ← peekAt 1
      if next == .punct .comma || next == .punct .rparen then
        let mut names := #[]
        repeat
          let (l, n) ← expectIdent "in identifier list"
          if gccBuiltinKeywords.contains n then
            fail "parse.expected" s!"expected a parameter name, found '{n}', a keyword in GCC"
          names := names.push (l, n)
          if !(← tryPunct .comma) then break
        return .identList names
  let mut ps := #[]
  let mut variadic := false
  repeat
    if (← tryPunct .ellipsis) then
      variadic := true
      break
    let l ← loc
    let specs ← declSpecs true
    if specs.isEmpty then
      fail "parse.expected" s!"expected a parameter declaration, found {describe (← peek)}"
    let d ← declarator true
    -- GNU attributes after the declarator apply to the parameter, as they
    -- do after an init-declarator (GCC). C23 attributes cannot be there.
    let as ← attributes (gnuOnly := true)
    if let some n := declName d then declareName n false
    ps := ps.push (.mk (← fin l) specs d as)
    if !(← tryPunct .comma) then break
  return .prototype ps variadic

/-- A type name (C11 6.7.7). -/
partial def typeName (abstractOnly : Bool := true) : P TypeName := nest do
  let l ← loc
  let specs ← declSpecs false
  if specs.isEmpty then
    fail "parse.expected" s!"expected a type name, found {describe (← peek)}"
  let _ := abstractOnly
  let d ← declarator true
  if (declName d).isSome then
    failAt l "parse.expected" "unexpected identifier in type name"
  return .mk (← fin l) specs d

/-- The name declared by a declarator, if any. -/
partial def declName : Declarator → Option String
  | .mk _ d => directName d

partial def directName : DirectDecl → Option String
  | .name _ n _ => some n
  | .abstract => none
  | .paren _ _ d => declName d
  | .array _ d _ _ _ _ => directName d
  | .func _ d _ _ => directName d

/-- The parameters of the function declarator that applies directly to the
declared name (the parameters a function definition's body sees). -/
partial def definitionParams : Declarator → Option Params
  | .mk _ d => directDefParams d

partial def directDefParams : DirectDecl → Option Params
  | .func _ inner ps _ =>
    match stripParens inner with
    | .name .. => some ps
    | _ => directDefParams inner
  | .array _ d _ _ _ _ => directDefParams d
  | .paren _ _ d => definitionParams d
  | _ => none

/-- Remove parentheses that contain no pointer. -/
partial def stripParens : DirectDecl → DirectDecl
  | .paren _ _ (.mk #[] d) => stripParens d
  | d => d

/-- An optional `asm("name")` label after a declarator, with the place of
its string literal. -/
partial def asmLabel : P (Option (Loc × StrLit)) := do
  if (← isKw .asm) then
    advance
    expectPunct .lparen "after 'asm'"
    let ml ← loc
    let s ← stringLiteral "in an asm label"
    let ml ← fin ml
    expectPunct .rparen
    return some (ml, s)
  return none

/-- Declare the names of a declaration in the current scope. -/
partial def declareDeclarator (specs : Array DeclSpec) (d : Declarator) : P Unit := do
  let isTypedef := specs.any fun | .storage _ .typedef => true | _ => false
  if let some n := declName d then declareName n isTypedef

/-- The init-declarator list of a declaration whose first declarator has
been parsed. Ends at the `;`. -/
partial def initDeclarators (specs : Array DeclSpec) (first : Declarator) (firstLoc : Loc) :
    P (Array InitDeclarator) := do
  let mut out := #[]
  let mut d := first
  let mut l := firstLoc
  let mut lead : Array Attribute := #[]
  repeat
    let lbl ← asmLabel
    -- GNU attributes only: C23 ones appertain to a declarator's name or
    -- suffix (`directDeclarator`) and cannot follow the whole declarator,
    -- as after a parenthesised one (GCC 14 rejects `int (g) [[gnu::unused]];`,
    -- #389).
    let as ← attributes (gnuOnly := true)
    declareDeclarator specs d
    let init ← if (← tryPunct .assign) then some <$> initializer else pure none
    out := out.push (.mk (← fin l) lead d lbl as init)
    if !(← tryPunct .comma) then break
    l ← loc
    -- Attributes before a later declarator apply to it (GCC); they are kept
    -- where they were written, as their arguments can declare names that
    -- the declarator sees.
    -- (GNU ones only, as after it: GCC 14 rejects `int a, [[gnu::unused]] b;`.)
    lead ← attributes (gnuOnly := true)
    d ← declarator false
  expectPunct .semi "after declaration"
  return out

/-- A declaration inside a block or `for` (not a function definition).
`lead` holds attributes already read before it, from `start`. -/
partial def declaration (lead : Array Attribute := #[]) (start : Option Loc := none) :
    P Declaration := do
  let l ← loc
  let l := match start with
    | some s => { l with first := s.first }
    | none => l
  if lead.isEmpty && (← isKw .staticAssert) then
    let (c, m) ← staticAssertBody
    return .staticAssert (← fin l) c m
  let specs := lead.map DeclSpec.attr ++ (← declSpecs true)
  if (← tryPunct .semi) then return .mk (← fin l) specs #[]
  let dl ← loc
  let d ← declarator false
  let inits ← initDeclarators specs d dl
  return .mk (← fin l) specs inits

-- Statements

/-- A GNU `asm` statement or file-scope `asm`, after the `asm` keyword. -/
partial def asmBody (l : Loc) : P AsmStmt := do
  let mut quals := #[]
  repeat
    match ← peek with
    | .kw .volatile => advance; quals := quals.push .volatile
    | .kw .inline => advance; quals := quals.push .inline
    | .kw .goto => advance; quals := quals.push .goto
    | _ => break
  expectPunct .lparen "after 'asm'"
  let template ← stringLiteral "as the asm template"
  -- `::` may arrive as one token in C23.
  let mut colons := 0
  let colon : P Nat := do
    if (← tryPunct .colon) then return 1
    if (← tryPunct .coloncolon) then return 2
    return 0
  let mut sections : Array (Array AsmOperand) := #[#[], #[]]
  let mut clobbers := #[]
  let mut labels := #[]
  let mut extended := false
  let mut pendingColons ← colon
  while pendingColons > 0 do
    extended := true
    colons := colons + 1
    pendingColons := pendingColons - 1
    if pendingColons > 0 then continue
    if colons ≤ 2 then
      -- Operands.
      let mut ops := #[]
      if !(← isPunct .colon) && !(← isPunct .coloncolon) && !(← isPunct .rparen) then
        repeat
          let ol ← loc
          let name ← do
            if (← tryPunct .lbracket) then
              let (_, n) ← expectIdent "as asm operand name"
              expectPunct .rbracket
              pure (some n)
            else pure none
          let c ← stringLiteral "as an asm constraint"
          expectPunct .lparen "before asm operand"
          let e ← nest expr
          expectPunct .rparen "after asm operand"
          ops := ops.push (.mk (← fin ol) name c e)
          if !(← tryPunct .comma) then break
      sections := sections.set! (colons - 1) ops
    else if colons == 3 then
      if !(← isPunct .colon) && !(← isPunct .rparen) then
        repeat
          clobbers := clobbers.push (← stringLiteral "as an asm clobber")
          if !(← tryPunct .comma) then break
    else if colons == 4 then
      if !(← isPunct .rparen) then
        repeat
          let (_, n) ← expectIdent "as asm goto label"
          labels := labels.push n
          if !(← tryPunct .comma) then break
    else fail "parse.expected" "too many ':' in asm statement"
    pendingColons ← colon
  expectPunct .rparen "to close the asm statement"
  return .mk (← fin l) quals template extended sections[0]! sections[1]! clobbers labels

partial def compound : P Stmt := nest do
  let l ← loc
  expectPunct .lbrace
  pushScope
  let items ← blockItems
  popScope
  expectPunct .rbrace "to close the block"
  return .compound (← fin l) items

/-- Block items up to the closing `}`, with recovery at statement
boundaries. -/
partial def blockItems : P (Array BlockItem) := do
  let mut items := #[]
  repeat
    for (pl, text) in ← takeLifted do items := items.push (.stmt (.pragma pl text))
    match ← peek with
    | .punct .rbrace | .eof => break
    | _ =>
      let m ← mark
      try
        items := items.push (← blockItem)
      catch e =>
        modify fun s => { s with diags := s.diags.push e.diag }
        rollback m
        -- After a missing `;`, resume at a token that can only start the
        -- next declaration or statement, so it is not lost; but not inside
        -- brackets the item opened (a member list, say), whose tokens
        -- belong to the item.
        let (braces, inside) ← openSince m.pos
        let t ← peek
        let isStmtKw : Bool := match t with
          | .kw .if | .kw .for | .kw .while | .kw .do | .kw .switch | .kw .return
          | .kw .goto | .kw .break | .kw .continue | .kw .case | .kw .default
          | .kw .asm => true
          | _ => false
        let boundary := startsOnlyDeclaration t || isStmtKw
        if inside then syncStatement m.pos braces
        else if !((← get).pos > m.pos && boundary) then syncStatement m.pos 0
  return items

partial def blockItem : P BlockItem := do
  let t ← peek
  -- A label (`name:`), even if `name` is a typedef name.
  if let .ident _ := t then
    if (← peekAt 1) == .punct .colon then return .stmt (← statement)
  if t == .kw .staticAssert then return .decl (← declaration)
  if let .pragma text := t then
    let l ← loc
    advance
    return .stmt (.pragma l text)
  if t == .kw .extension then
    -- `__extension__` (possibly repeated) before a declaration or an
    -- expression.
    if (← extensionStartsDecl) then
      let first := (← loc).first
      while (← isKw .extension) do advance
      return .decl ((← withExt declaration).startAt first)
  if t == .kw .attribute || (← atStdAttr) then
    -- Attributes start either a declaration or an attributed statement.
    -- They are read once and handed to the declaration: re-reading them
    -- could see bindings that their own arguments introduced.
    let start ← loc
    -- (As `attributes`, noting whether there is a GNU specifier, even an
    -- empty one, `__attribute__(())`.)
    let mut as := #[]
    let mut gnu := false
    repeat
      if (← isKw .attribute) then
        gnu := true
        as := as ++ (← attributes (gnuOnly := true))
      else if (← atStdAttr) then as := as ++ (← stdAttrSpec)
      else break
    -- A GNU attribute specifier makes the block item a declaration, as in
    -- GCC 14, whatever follows but a `;` (an attribute statement): its
    -- attributes are declaration specifiers, and without a type specifier
    -- the declaration has implicit `int` (`__attribute__((unused)) f();`,
    -- #389).
    if gnu && !(← isPunct .semi) then
      return .decl (← declaration as start)
    let isLabel ← do
      if let .ident _ := ← peek then pure ((← peekAt 1) == .punct .colon) else pure false
    if !isLabel && (← startsDeclSpec (← peek)) then
      return .decl (← declaration as start)
    return .stmt (← attributedStatement as start)
  if (← startsDeclSpec t) then return .decl (← declaration)
  return .stmt (← statement)

/-- At `__extension__`: whether the repeated keyword is followed by a
declaration (or a static assertion) rather than an expression. -/
partial def extensionStartsDecl : P Bool := do
  let mut k := 1
  while (← peekAt k) == .kw .extension do k := k + 1
  let t ← peekAt k
  if t == .kw .staticAssert then return true
  startsDeclSpec t

/-- The statement after attributes `as`, which start at `start`: a null
statement, an expression statement or a labeled statement keeps them (and
starts at `start`); on other statements they are ignored with a warning, as
GCC does. (In a block, GNU attributes not followed by `;` begin a
declaration instead, `blockItem`; #389.) -/
partial def attributedStatement (as : Array Attribute) (start : Loc) : P Stmt := do
  let l ← loc
  if (← tryPunct .semi) then return .expr { (← fin l) with first := start.first } as none
  let st ← statement
  match st with
  | .expr l' as' e => return .expr { l' with first := start.first } (as ++ as') e
  | .labeled l' n as' s =>
    -- C23 attributes (before the label) first, then GNU ones (after the
    -- colon), the order in which they are printed.
    let all := as ++ as'
    return .labeled { l' with first := start.first } n ((all.filter fun | .mk _ _ _ _ std => std) ++
      (all.filter fun | .mk _ _ _ _ std => !std)) s
  | st =>
    if !as.isEmpty then
      warn l "parse.ignored-attribute" "attributes at the beginning of this statement are ignored"
    -- GCC 14 checks their C23 syntax all the same (`[[gnu::noreturn(1)]]
    -- return;` is an error; #376 review), those GCC knows on x86-64 only
    -- (`x86AttrArities`) on that target (#389).
    for .mk al ns name args std in as do
      if std then
        if let some m := c23AttrSyntaxError? ns name args (← get).x86 then
          report al "attr.bad-argument" m
    -- (Kept, for their arguments: GCC types `assume`'s, #520.)
    if as.isEmpty then return st
    return .attributed { st.loc with first := start.first } as st

/-- Skip to the end of the current statement after an error: past the next
`;` at the same brace level, or to (not past) a `}` that closes the
current block. `level0` is the number of braces the failed item opened and
did not close (inside a member list, say): their tokens are skipped, and
the item then ends at a `;`. Always makes progress. -/
partial def syncStatement (startPos : Nat) (level0 : Nat) : P Unit := do
  if (← get).pos == startPos then advance
  let mut level := level0
  repeat
    match ← peek with
    | .eof => break
    | .punct .lbrace => level := level + 1; advance
    | .punct .rbrace =>
      if level == 0 then break
      level := level - 1
      advance
      if level == 0 && level0 == 0 then break
    | .punct .semi =>
      advance
      if level == 0 then break
    | _ => advance

partial def statement : P Stmt := nest do
  let t ← peekTok
  let l ← loc
  match t.kind with
  | .ident n =>
    if (← peekAt 1) == .punct .colon then
      advance; advance
      -- GNU label attributes; C23 attributes after the colon belong to the
      -- statement.
      let as ← attributes (gnuOnly := true)
      let body ← labeledBody
      return .labeled (← fin l) n as body
    exprStatementAt l
  | .kw .case =>
    advance
    let lo ← constExpr
    if (← isPunct .ellipsis) then
      gnuOnly "a case range"
      advance
      let hi ← constExpr
      expectPunct .colon "after case range"
      let body ← labeledBody
      return .caseRange (← fin l) lo hi body
    expectPunct .colon "after case label"
    let body ← labeledBody
    return .case (← fin l) lo body
  | .kw .default =>
    advance
    expectPunct .colon "after 'default'"
    let body ← labeledBody
    return .default (← fin l) body
  | .punct .lbrace => compound
  | .kw .if =>
    advance
    withScope do
      expectPunct .lparen "after 'if'"
      let openAt := (← get).pos - 1
      let c ← bracketed openAt do
        let c ← expr
        expectPunct .rparen "after the condition"
        pure c
      let c := c.getD (skippedExpr l)
      let th ← withScope statement
      let el ← if (← tryKw .else) then some <$> withScope statement else pure none
      return .if (← fin l) c th el
  | .kw .switch =>
    advance
    withScope do
      expectPunct .lparen "after 'switch'"
      let openAt := (← get).pos - 1
      let e ← bracketed openAt do
        let e ← expr
        expectPunct .rparen
        pure e
      let e := e.getD (skippedExpr l)
      let body ← withScope statement
      return .switch (← fin l) e body
  | .kw .while =>
    advance
    withScope do
      expectPunct .lparen "after 'while'"
      let openAt := (← get).pos - 1
      let c ← bracketed openAt do
        let c ← expr
        expectPunct .rparen
        pure c
      let c := c.getD (skippedExpr l)
      let body ← withScope statement
      return .while (← fin l) c body
  | .kw .do =>
    advance
    withScope do
      let body ← withScope statement
      if !(← tryKw .while) then fail "parse.expected" "expected 'while' after 'do' body"
      expectPunct .lparen
      let c ← expr
      expectPunct .rparen
      expectPunct .semi "after 'do' statement"
      return .doWhile (← fin l) body c
  | .kw .for =>
    advance
    withScope do
      expectPunct .lparen "after 'for'"
      let openAt := (← get).pos - 1
      -- Each clause is recovered apart, at the `;` that ends it or the
      -- header's `)` (`bracketedCore`), so that the later clauses are
      -- still read, and declare what they declare.
      let (init, closed) ← bracketedCore openAt true do
        if (← tryPunct .semi) then pure ForInit.none
        else if (← startsDeclSpec (← peek)) || (← isKw .staticAssert) then
          pure (.decl (← declaration))
        else if (← isKw .extension) && (← extensionStartsDecl) then
          -- `__extension__` before a declaration, as in a block.
          let first := (← loc).first
          while (← isKw .extension) do advance
          pure (.decl ((← withExt declaration).startAt first))
        else if (← isKw .attribute) || (← atStdAttr) then
          -- Attributes can only start a declaration here.
          let start ← loc
          let as ← attributes
          pure (.decl (← declaration as start))
        else
          let e ← expr
          expectPunct .semi "in 'for'"
          pure (.expr e)
      let init := init.getD .none
      let (c, closed) ← if closed then pure (none, true) else do
        let (c, closed) ← bracketedCore openAt true do
          let c ← if (← isPunct .semi) then pure none else some <$> expr
          expectPunct .semi "in 'for'"
          pure c
        pure (c.getD none, closed)
      let step ← if closed then pure none else do
        let step ← bracketed openAt do
          let step ← if (← isPunct .rparen) then pure none else some <$> expr
          expectPunct .rparen "after 'for' clauses"
          pure step
        pure step.join
      let body ← withScope statement
      return .for (← fin l) init c step body
  | .kw .goto =>
    advance
    if (← isPunct .star) then
      gnuOnly "a computed goto ('goto *expr;')"
      advance
      let e ← expr
      expectPunct .semi "after 'goto *'"
      return .computedGoto (← fin l) e
    let (_, n) ← expectIdent "after 'goto'"
    expectPunct .semi "after 'goto'"
    return .goto (← fin l) n
  | .kw .continue => advance; expectPunct .semi "after 'continue'"; return .continue (← fin l)
  | .kw .break => advance; expectPunct .semi "after 'break'"; return .break (← fin l)
  | .kw .return =>
    advance
    let e ← if (← isPunct .semi) then pure none else some <$> expr
    expectPunct .semi "after 'return'"
    return .return (← fin l) e
  | .kw .asm =>
    advance
    let a ← asmBody l
    expectPunct .semi "after asm statement"
    -- The statement's span includes the `;`.
    let .mk _ q tmpl ext outs ins cl lbls := a
    return .asm (.mk (← fin l) q tmpl ext outs ins cl lbls)
  | .pragma text =>
    -- Before a sub-statement (a block item is handled by `blockItem`).
    advance
    let body ← statement
    return .withPragma (← fin l) text body
  | .punct .semi => advance; return .expr l #[] none
  | .kw .attribute =>
    let as ← attributes
    if (← tryPunct .semi) then return .expr (← fin l) as none
    fail "parse.expected" "expected ';' after statement attributes"
  | _ =>
    if (← atStdAttr) then
      let as ← stdAttrSpec
      return ← attributedStatement as l
    exprStatementAt l

/-- The statement after a label. C17 requires a statement; a declaration
directly after a label is an error before C23. -/
partial def labeledBody : P Stmt := do
  if (← isPunct .rbrace) then
    fail "parse.label-at-end" "a label must be followed by a statement"
  statement

/-- An expression statement that starts at `l`, the current token. -/
partial def exprStatementAt (l : Loc) : P Stmt := do
  let e ← expr
  expectPunct .semi "after expression"
  return .expr (← fin l) #[] (some e)

-- External declarations

partial def externalDecl : P ExternalDecl := do
  let l ← loc
  match ← peek with
  | .pragma text => advance; return .pragma l text
  | .punct .semi =>
    advance
    if !(← dialect).gnu then
      report l "parse.empty-declaration" "ISO C does not allow an extra ';' outside a function"
    return .empty l
  | .kw .asm =>
    advance
    let a ← asmBody l
    expectPunct .semi "after file-scope asm"
    match a with
    | .mk _ #[] tmpl false _ _ _ _ => return .asm (← fin l) tmpl
    | .mk _ #[] _ _ _ _ _ _ => failAt l "parse.file-scope-asm" "file-scope asm cannot have operands"
    | _ => failAt l "parse.file-scope-asm" "file-scope asm cannot have qualifiers (volatile, inline or goto)"
  | .kw .staticAssert =>
    let (c, m) ← staticAssertBody
    return .decl (.staticAssert (← fin l) c m)
  | .kw .extension =>
    -- Iterate rather than recurse: the repetition is unbounded. The
    -- declaration starts at the first `__extension__`.
    while (← isKw .extension) do advance
    return (← withExt externalDecl).startAt l.first
  | _ =>
    let p0 := (← get).pos
    let specs ← declSpecs true
    if specs.isEmpty then
      -- Only empty attribute specifiers (`[[]];`, an attribute declaration,
      -- or GNU `__attribute__(());`): a declaration without specifiers.
      if (← get).pos > p0 && (← tryPunct .semi) then return .decl (.mk (← fin l) #[] #[])
      -- Without specifiers only an implicit-int declaration can follow; the
      -- elaborator diagnoses it.
      match ← peek with
      | .ident _ | .punct .star | .punct .lparen => pure ()
      | t => fail "parse.expected-declaration" s!"expected a declaration, found {describe t}"
    if (← tryPunct .semi) then return .decl (.mk (← fin l) specs #[])
    let dl ← loc
    let (d, paramScope) ← declaratorScope false
    -- A function definition: a function declarator followed by `{` or by
    -- K&R parameter declarations.
    let isFuncDecl := (definitionParams d).isSome
    let t ← peek
    let startsKR ← do
      if !isFuncDecl then pure false
      else
        match definitionParams d with
        | some (.identList _) => startsDeclSpec t
        | _ => pure false
    if isFuncDecl && (t == .punct .lbrace || startsKR) then
      declareDeclarator specs d
      if (← dialect).std != .c23 then checkParamNames d
      pushScope
      let mut krDecls := #[]
      while !(← isPunct .lbrace) do
        if (← peek) == .eof then fail "parse.expected" "expected function body"
        krDecls := krDecls.push (← declaration)
      -- The body sees the parameters, and every other name declared in the
      -- parameter list, such as enumerators (C11 6.2.1p4).
      match definitionParams d, paramScope with
      | some (.prototype ..), some scope =>
        for (n, b) in scope do declareName n b
      | some (.prototype ps _), none =>
        for p in ps do
          match p with
          | .mk _ _ pd _ => if let some n := declName pd then declareName n false
      | some (.identList ns), _ => for (_, n) in ns do declareName n false
      | _, _ => pure ()
      let body ← compound
      popScope
      return .func { loc := (← fin l), specs, decl := d, krDecls, body }
    let inits ← initDeclarators specs d dl
    return .decl (.mk (← fin l) specs inits)

/-- Before C23, every parameter of a function definition needs a name,
except a lone `void` (C11 6.9.1p5). A lone unnamed parameter whose type is
a typedef name may be `void`; the elaborator checks it. -/
partial def checkParamNames (d : Declarator) : P Unit := do
  let some (.prototype ps _) := definitionParams d | return
  let loneVoid := ps.size == 1 && match ps[0]? with
    | none => false
    | some (ParamDecl.mk _ specs (.mk #[] .abstract) _) =>
      specs.all fun
        | .type (.base _ .void) | .type (.typedefName ..) | .qual .. | .attr _ => true
        | _ => false
    | _ => false
  if loneVoid then return
  for p in ps do
    let .mk pl _ pd _ := p
    if (declName pd).isNone then
      report pl "parse.param-name"
        "omitting a parameter name in a function definition requires C23"

end

/-- Skip to the next external-declaration boundary after an error: past a
`;` or a `}` at brace level 0. `level0` is the number of braces the failed
declaration opened and did not close. Always makes progress. -/
partial def syncExternal (startPos : Nat) (level0 : Nat) : P Unit := do
  if (← get).pos == startPos then advance
  let mut level := level0
  repeat
    match ← peek with
    | .eof => break
    | .punct .lbrace => level := level + 1; advance
    | .punct .rbrace =>
      advance
      if level ≤ 1 then
        -- A `;` directly after the closing brace belongs to this declaration
        -- (also when the error was inside the braces, at level 0).
        let _ ← tryPunct .semi
        break
      level := level - 1
    | .punct .semi =>
      advance
      if level == 0 then break
    | _ => advance

/-- Where to resume after an error in an external declaration that started
at `start`: when the failed parse made progress and stopped at a token that
can only start a declaration (typically after a missing `;`), resume there,
so the next declaration is not lost, unless that token is inside brackets
the declaration opened (in a member list, it starts a member, not an
external declaration); otherwise skip to the next boundary. -/
def recoverExternal (start : Nat) : P Unit := do
  let (braces, inside) ← openSince start
  if !inside && (← get).pos > start && startsOnlyDeclaration (← peek) then return
  syncExternal start braces

def translationUnit : P TranslationUnit := do
  let mut decls := #[]
  repeat
    for (l, text) in ← takeLifted do decls := decls.push (.pragma l text)
    if (← peek) == .eof then break
    let m ← mark
    try
      decls := decls.push (← externalDecl)
    catch e =>
      modify fun s => { s with diags := s.diags.push e.diag }
      rollback m
      recoverExternal m.pos
    -- Defensive: every iteration consumes a token.
    if (← get).pos == m.pos && (← peek) != .eof then advance
  return { decls }

/-- Whether a pragma is one whose position GCC's parser checks, so that it
may only appear between declarations, statements or members, or before a
sub-statement: `pack`, `weak`, `redefine_extname`, `scalar_storage_order`,
`message`, and the `GCC` pragmas `visibility`, `diagnostic`, `optimize`,
`push_options`, `pop_options`, `reset_options`, `target`, `ivdep`,
`unroll`, `novector` and `pch_preprocess`. GCC ignores every other pragma
(it names no pragma it knows, or is handled by the preprocessor), wherever
it appears. -/
def positionalPragma (text : String) : Bool :=
  let spaced := text.map fun c => if c.isWhitespace then ' ' else c
  let words := (spaced.splitOn " ").filter (!·.isEmpty) |>.map fun w =>
    (w.splitOn "(").headD ""
  match words with
  | w :: rest =>
    ["pack", "weak", "redefine_extname", "scalar_storage_order", "message"].contains w ||
    (w == "GCC" && match rest with
      | w2 :: _ => ["visibility", "diagnostic", "optimize", "push_options", "pop_options",
          "reset_options", "target", "ivdep", "unroll", "novector", "pch_preprocess"].contains w2
      | [] => false)
  | [] => false

/-- Take the pragmas that GCC ignores wherever they appear (see
`positionalPragma`) out of the token stream, so that they cannot interrupt
the grammar. Each is returned with the index, in the new stream, of the
token that followed it; the item lists of the tree keep them, at the first
item boundary at or after that token. Also returns, when a pragma was
lifted, the index in `toks` of each token of the new stream
(`PState.orig`), and the index in `toks` of each lifted pragma. -/
def liftPragmas (toks : Array Token) :
    Array Token × Array (Nat × SrcPos × String) × Array Nat × Array Nat :=
  let lifts (t : Token) := match t.kind with
    | .pragma text => !positionalPragma text
    | _ => false
  match toks.findIdx? lifts with
  | none => (toks, #[], #[], #[])
  | some k =>
    -- The tokens before the first lifted pragma are kept as they are, and
    -- the loop is a recursive function of its accumulators, not a `for`
    -- loop over a tuple of them (#539).
    go k (toks.extract 0 k) #[] (Array.range k) #[]
where
  go (i : Nat) (out : Array Token) (lifted : Array (Nat × SrcPos × String)) (orig liftedAt : Array Nat) :
      Array Token × Array (Nat × SrcPos × String) × Array Nat × Array Nat :=
    if h : i < toks.size then
      let t := toks[i]
      match t.kind with
      | .pragma text =>
        if !positionalPragma text then
          go (i + 1) out (lifted.push (out.size, t.pos, text)) orig (liftedAt.push i)
        else go (i + 1) (out.push t) lifted (orig.push i) liftedAt
      | _ => go (i + 1) (out.push t) lifted (orig.push i) liftedAt
    else (out, lifted, orig, liftedAt)
  termination_by toks.size - i

/-- Parse a token stream. A stream that does not end in `.eof` (only the
lexer guarantees one) gets an end-of-file token after its last token. Also
returns the tokens that the tree's locations index (`Loc.first`,
`Loc.last`): the stream, with that end-of-file token. `x86`: the target is
x86-64 (`PCold.x86`). -/
def parseFull (d : Dialect) (toks : Array Token) (x86 : Bool := false) :
    TranslationUnit × Array Diagnostic × Array Token :=
  let toks := match toks.back? with
    | some t =>
      if t.kind == .eof then toks
      else toks.push { t with kind := .eof, gnuOnly := none, stop := 0, pp := 0 }
    | none => #[{ kind := .eof, pos := { file := "<empty>", line := 1, col := 1 } }]
  let (out, lifted, orig, liftedAt) := liftPragmas toks
  let s0 : PState := { toks := out, cold := { dialect := d, x86, lifted, orig, liftedAt } }
  match translationUnit.run s0 with
  | .ok tu s => ({ tu with extRegions := s.extRegions, sections := sectionsOf toks }, s.diags, toks)
  | .error e s => ({ decls := #[], sections := sectionsOf toks }, s.diags.push e.diag, toks)

/-- The contexts that `parseLogged` records: the name log, and each
token's context (`Context.pack`; 0 for a token never consumed). -/
structure ParseLog where
  nameLog : Array (String × Nat) := #[]
  ctxAt : Array Nat := #[]
  /-- Every attribute specifier, once, in order of its first token
  (`PState.specifiers`). -/
  specifiers : Array Loc := #[]
  deriving Inhabited

/-- The specifiers of `PState.specifiers`, sorted, each once. (By merge
sort, `ArraySort.mergeSortBy`: they are recorded in order, with those
parsed again after backtracking repeated, and `Array.qsort` is quadratic
on sorted runs and on runs of equal elements. Specifiers with the same
first and last tokens are equal.) -/
def sortSpecifiers (ls : Array Loc) : Array Loc :=
  let ls := ArraySort.mergeSortBy
    (fun a b => a.first < b.first || (a.first == b.first && a.last < b.last)) ls
  ls.foldl (init := #[]) fun acc l =>
    match acc.back? with
    | some p => if p.first == l.first && p.last == l.last then acc else acc.push l
    | none => acc.push l

/-- `parseFull`, also recording the context of every token (`ParseLog`),
for the reconstruction test: the bindings of names when it was consumed,
replayed from the name log, the open scopes and `__extension__`. -/
def parseLogged (d : Dialect) (toks : Array Token) (x86 : Bool := false) :
    TranslationUnit × Array Diagnostic × Array Token × ParseLog :=
  let toks := match toks.back? with
    | some t =>
      if t.kind == .eof then toks
      else toks.push { t with kind := .eof, gnuOnly := none, stop := 0, pp := 0 }
    | none => #[{ kind := .eof, pos := { file := "<empty>", line := 1, col := 1 } }]
  let (out, lifted, orig, liftedAt) := liftPragmas toks
  let s0 : PState := { toks := out, cold := { dialect := d, x86, lifted, orig, liftedAt, log := true,
                                                ctxAt := Array.replicate toks.size 0 } }
  match translationUnit.run s0 with
  | .ok tu s => ({ tu with extRegions := s.extRegions, sections := sectionsOf toks }, s.diags, toks,
                 { nameLog := s.nameLog, ctxAt := s.ctxAt, specifiers := sortSpecifiers s.specifiers })
  | .error e s => ({ decls := #[], sections := sectionsOf toks }, s.diags.push e.diag, toks,
                    { nameLog := s.nameLog, ctxAt := s.ctxAt, specifiers := sortSpecifiers s.specifiers })

/-- The grammar entry points that the reconstruction test re-parses a
node's text with. -/
inductive Entry where
  | expr
  | stmt
  /-- A statement that is a block item (`blockItem`: after attributes,
  say). -/
  | blockItem
  | externalDecl
  deriving DecidableEq, Repr, Inhabited

/-- What `reparse` gives. -/
inductive Reparsed where
  | expr (e : Expr)
  | stmt (s : Stmt)
  | externalDecl (d : ExternalDecl)

/-- Parse `toks` (the lexed text of a node) with the grammar entry point
`entry`, in a context: the innermost bindings of names `top` (as
`Names.top`), `scopes` open scopes, and GNU syntax allowed or not (`ext`,
as under `__extension__`). The tokens must all be consumed, without an
error: otherwise the first error (`parse.reparse` when the text continues
after the node). -/
def reparse (d : Dialect) (toks : Array Token) (entry : Entry) (top : HashMap String Nat)
    (scopes : Nat) (ext : Bool) : Except Diagnostic Reparsed :=
  let toks := match toks.back? with
    | some t => if t.kind == .eof then toks else toks.push { t with kind := .eof, stop := 0, pp := 0 }
    | none => #[{ kind := .eof, pos := { file := "<empty>", line := 1, col := 1 } }]
  -- The context's bindings are read, not written (`Names.base`): the
  -- caller keeps them for the next node. (Without the target, the
  -- x86-64-only attribute checks, `PCold.x86`, are not made: they can only
  -- reject.)
  let s0 : PState := { toks, cold := { dialect := d }, names := { base := top }, scopeNames := Array.replicate (max scopes 1) #[],
                       ext }
  let go : P Reparsed := do
    let r ← match entry with
      | .expr => Reparsed.expr <$> expr
      | .stmt => Reparsed.stmt <$> statement
      | .blockItem => do
        match ← blockItem with
        | .stmt s => pure (Reparsed.stmt s)
        | .decl _ => fail "parse.reparse" "the text is a declaration, not a statement"
      | .externalDecl => Reparsed.externalDecl <$> externalDecl
    if (← peek) != .eof then fail "parse.reparse" s!"the text continues after it, at {describe (← peek)}"
    return r
  match go.run s0 with
  | .ok r s =>
    match s.diags.find? (·.severity == .error) with
    | some dg => .error dg
    | none => .ok r
  | .error e _ => .error e.diag

/-- Parse a token stream (`parseFull` without the tokens). -/
def parse (d : Dialect) (toks : Array Token) (x86 : Bool := false) : TranslationUnit × Array Diagnostic :=
  let (tu, ds, _) := parseFull d toks x86
  (tu, ds)

/-- Lex and parse preprocessed text. Also returns the files that line
markers flagged as system headers. The places are those in the text; with
the built-in preprocessor's provenance of the text,
`Syntax.parseTextFullWithProvenance` (`LeanCFrontend.Frontend`) gives each
token's place in the file, as the frontend's own run does. -/
def parseTextFull (d : Dialect) (file text : String) (x86 : Bool := false) :
    TranslationUnit × Array Diagnostic × Std.HashSet String :=
  let (toks, lexDiags) := lex d file text
  let ds := lexDiags.map fun ld =>
    Diagnostic.error ld.id ld.message (some ⟨ld.pos, ld.pos⟩)
  let sys := systemFiles toks
  let (tu, pds) := parse d toks x86
  (tu, ds ++ pds, sys)

/-- Lex and parse preprocessed text. -/
def parseText (d : Dialect) (file text : String) (x86 : Bool := false) : TranslationUnit × Array Diagnostic :=
  let (tu, ds, _) := parseTextFull d file text x86
  (tu, ds)

end LeanCFrontend.Syntax
