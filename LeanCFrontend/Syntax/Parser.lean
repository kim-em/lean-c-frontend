/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Syntax.Cst
import LeanCFrontend.Syntax.Lexer
import LeanCFrontend.Dialect

/-!
# The parser

A recursive-descent parser for the token stream, with precedence climbing
for binary operators. It tracks which identifiers are typedef names in each
scope, as C requires (C11 6.7.8: a typedef name is a type specifier).

**Recovery.** A syntax error inside an external declaration or a statement
is recorded, and parsing resumes at the next declaration or statement
boundary, with the scope stack and every name binding made by the discarded
syntax rolled back (through an undo log), so later diagnostics are genuine.

**Dialects.** GNU-only productions (statement expressions, case ranges,
range designators, empty member lists and extra `;` in them) are errors
outside the `gnu*` dialects, except under `__extension__` and in system
headers, as with GCC's `-pedantic-errors`.

**Syntax only.** The parser keeps syntax that the elaborator rejects, such as
inline `asm` statements (rejected before milestone 13, with a diagnostic
naming the enclosing function) and `_Complex` types, so the parse emits
(`--emit=parse`, `--emit=parse-roundtrip`) accept them.

**Bounded nesting.** Every recursion on depth the input controls (nested
expressions, call arguments and subscripts, generic selections, type names
and specifiers, declarators, initialiser lists, statements and attribute
arguments) goes through `nest`, and is bounded by `maxNesting`, as is the
length of chains of binary and postfix operators, which become nested trees. Exceeding it is a "too deeply nested" error, not
stack exhaustion; every later phase can then recurse over the tree safely.
-/

namespace LeanCFrontend.Syntax

open Std

/-- The bound on syntactic nesting depth (C11 5.2.4.1 requires at least 63
levels of parentheses and 127 of blocks). -/
def maxNesting : Nat := 1024

structure PState where
  toks : Array Token
  pos : Nat := 0
  dialect : Dialect
  /-- Ordinary-identifier scopes, innermost last; `true` marks a typedef name. -/
  scopes : Array (HashMap String Bool) := #[{}]
  diags : Array Diagnostic := #[]
  depth : Nat := 0
  /-- The undo log of name bindings: the scope index, the name and its
  previous binding in that scope. Recovery replays it backwards to roll
  back bindings made by discarded syntax. -/
  undo : Array (Nat × String × Option Bool) := #[]
  /-- Inside `__extension__`: GNU-only syntax is allowed. -/
  ext : Bool := false
  /-- The prototype scope of the last function declarator that applies
  directly to a declared name: the scope of a function definition's
  parameters, including tags and enumerators declared in the list. -/
  defParamScope : Option (HashMap String Bool) := none

/-- A syntax error that abandons the current declaration or statement. -/
structure PError where
  diag : Diagnostic
  deriving Inhabited

abbrev P := EStateM PError PState

namespace P

def peekTok : P Token := do
  let s ← get
  return s.toks[s.pos]?.getD (s.toks.back?.getD default)

def peekAt (k : Nat) : P TokKind := do
  let s ← get
  return (s.toks[s.pos + k]?.map (·.kind)).getD .eof

def peek : P TokKind := return (← peekTok).kind

def loc : P Loc := return ⟨(← peekTok).pos⟩

def advance : P Unit := modify fun s =>
  if s.pos + 1 < s.toks.size then { s with pos := s.pos + 1 } else s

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

def fail (id msg : String) : P α := do
  let t ← peekTok
  throw { diag := Diagnostic.error id msg (rangeOf t.pos) }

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

/-- Enter a nested construct; fails cleanly beyond `maxNesting`. -/
def nest (x : P α) : P α := do
  let s ← get
  if s.depth ≥ maxNesting then
    fail "parse.too-deeply-nested" s!"too deeply nested (the limit is {maxNesting} levels)"
  set { s with depth := s.depth + 1 }
  let r ← x
  modify fun s => { s with depth := s.depth - 1 }
  return r

-- Scopes.

def pushScope : P Unit := modify fun s => { s with scopes := s.scopes.push {} }
def popScope : P Unit := modify fun s =>
  if s.scopes.size > 1 then { s with scopes := s.scopes.pop } else s

/-- Pop the innermost scope and return it. -/
def popScopeGet : P (HashMap String Bool) := do
  let s ← get
  if s.scopes.size > 1 then
    let m := s.scopes.back!
    set { s with scopes := s.scopes.pop }
    return m
  return {}

def withScope (x : P α) : P α := do
  pushScope
  let r ← x
  popScope
  return r

def declareName (name : String) (isTypedef : Bool) : P Unit := modify fun s =>
  let i := s.scopes.size - 1
  let old := s.scopes[i]!.get? name
  { s with scopes := s.scopes.modify i (·.insert name isTypedef),
           undo := s.undo.push (i, name, old) }

/-- What recovery restores: the position to resume from and the sizes of the
scope stack and the undo log. (Only these are kept, not the whole state:
holding a state would share, and so copy on the next insertion, the
file-scope table.) -/
structure Mark where
  pos : Nat
  scopes : Nat
  undo : Nat
  depth : Nat
  ext : Bool

def mark : P Mark := do
  let s ← get
  return { pos := s.pos, scopes := s.scopes.size, undo := s.undo.size, depth := s.depth,
           ext := s.ext }

/-- Discard the scopes opened since `m`, and roll back every binding made
since `m` in the scopes that remain. -/
def rollback (m : Mark) : P Unit := do
  let s ← get
  let undo := s.undo
  let mut scopes := s.scopes
  -- Release the state's references, so the maps are updated in place.
  set { s with scopes := #[], undo := #[] }
  scopes := scopes.extract 0 m.scopes
  let mut i := undo.size
  while i > m.undo do
    i := i - 1
    let (k, n, old) := undo[i]!
    if k < m.scopes then
      scopes := scopes.modify k fun t => match old with
        | some b => t.insert n b
        | none => t.erase n
  modify fun s => { s with scopes, undo := undo.extract 0 m.undo, depth := m.depth, ext := m.ext }

/-- Run `x` with GNU-only syntax allowed (after `__extension__`). -/
def withExt (x : P α) : P α := do
  let old := (← get).ext
  modify fun s => { s with ext := true }
  let r ← x
  modify fun s => { s with ext := old }
  return r

def isTypedefName (name : String) : P Bool := do
  let s ← get
  let mut i := s.scopes.size
  while i > 0 do
    i := i - 1
    match s.scopes[i]!.get? name with
    | some b => return b
    | none => pure ()
  return false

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
    | .typeofUnqual | .builtinVaList | .int128 | .bitInt | .decimalFloat | .autoType => true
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
    | .restrict | .atomic | .alignas | .attribute | .typeof | .typeofUnqual
    | .builtinVaList | .int128 | .bitInt | .decimalFloat | .autoType => true
    | _ => false
  | .ident n => isTypedefName n
  | _ => return false

/-- Whether the next tokens are `[[`, which starts a C23 attribute
specifier. -/
def atStdAttr : P Bool := do
  return (← dialect).std == .c23 && (← peek) == .punct .lbracket &&
    (← peekAt 1) == .punct .lbracket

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
  let mut pfx := EncPrefix.none
  let mut elems : Array StrElem := #[]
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
    | .staticAssert | .extension | .builtinVaList | .int128 | .bitInt | .decimalFloat
    | .autoType => true
    | _ => false
  | .pragma _ => true
  | _ => false

/-! ## The grammar -/

mutual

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
  expectPunct .lbracket; expectPunct .lbracket
  let mut attrs := #[]
  repeat
    if (← isPunct .rbracket) then break
    if (← tryPunct .comma) then continue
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
          (ns.isNone && (name == "deprecated" || name == "nodiscard"))
        let a ← if known then do
            let es ← if (← isPunct .rparen) then pure #[] else nest exprList
            pure (AttrArgs.exprs es)
          else pure (AttrArgs.tokens (← balancedTokens))
        expectPunct .rparen
        pure a
      else pure .none
    attrs := attrs.push (.mk l ns name args true)
  expectPunct .rbracket; expectPunct .rbracket
  return attrs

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
      advance
      expectPunct .lparen "after '__attribute__'"
      expectPunct .lparen "after '__attribute__('"
      repeat
        if (← isPunct .rparen) then break
        if (← tryPunct .comma) then continue
        let l ← loc
        let name ← attrName
        let args ← do
          if (← tryPunct .lparen) then
            let es ← if (← isPunct .rparen) then pure #[] else nest exprList
            expectPunct .rparen
            pure (AttrArgs.exprs es)
          else pure .none
        out := out.push (.mk l none name args false)
      expectPunct .rparen; expectPunct .rparen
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
    | .str s => parts := parts.push ((⟨t.pos⟩ : Loc), s); advance
    | _ => break
  if parts.isEmpty then
    fail "parse.expected" s!"expected a string literal {what}, found {describe (← peek)}"
  concatStrings parts

-- Expressions

partial def primary : P Expr := do
  let t ← peekTok
  let l : Loc := ⟨t.pos⟩
  match t.kind with
  | .ident n =>
    if (← isTypedefName n) then
      fail "parse.unexpected-type" s!"unexpected type name '{n}'; expected an expression"
    advance; return .ident l n
  | .int v => advance; return .int l v
  | .float v => advance; return .float l v
  | .char v => advance; return .char l v
  | .str _ => return .string l (← stringLiteral "")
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
      return .stmtExpr l body
    advance
    let e ← nest expr
    expectPunct .rparen
    return e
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
      assocs := assocs.push (.mk al ty e)
      if !(← tryPunct .comma) then break
    expectPunct .rparen
    return .generic l ctrl assocs
  | .kw .builtinVaArg => nest do
    advance
    expectPunct .lparen
    let ap ← assignExpr
    expectPunct .comma
    let ty ← typeName
    expectPunct .rparen
    return .vaArg l ap ty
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
        path := path.push (.field dl n)
      else if (← tryPunct .lbracket) then
        let e ← expr
        expectPunct .rbracket
        path := path.push (.index dl e)
      else break
    expectPunct .rparen
    return .offsetof l ty path
  | .kw .builtinTypesCompatibleP => nest do
    advance
    expectPunct .lparen
    let t1 ← typeName
    expectPunct .comma
    let t2 ← typeName
    expectPunct .rparen
    return .typesCompatible l t1 t2
  | k => fail "parse.expected-expression" s!"expected an expression, found {describe k}"

partial def postfixOps (e0 : Expr) : P Expr := do
  let mut e := e0
  let mut chain := 0
  repeat
    let l ← loc
    let t ← peek
    let e' ← match t with
      | .punct .lbracket =>
        advance
        let i ← nest expr
        expectPunct .rbracket
        pure (some (Expr.index l e i))
      | .punct .lparen =>
        advance
        let args ← if (← isPunct .rparen) then pure #[] else nest exprList
        expectPunct .rparen "to close the argument list"
        pure (some (.call l e args))
      | .punct .dot =>
        advance
        let (_, n) ← expectIdent "after '.'"
        pure (some (.member l e n))
      | .punct .arrow =>
        advance
        let (_, n) ← expectIdent "after '->'"
        pure (some (.arrow l e n))
      | .punct .inc => advance; pure (some (.postInc l e))
      | .punct .dec => advance; pure (some (.postDec l e))
      | _ => pure none
    match e' with
    | some x =>
      chain := chain + 1
      if (← get).depth + chain ≥ maxNesting then
        fail "parse.too-deeply-nested" s!"expression too deeply nested (the limit is {maxNesting} levels)"
      e := x
    | none => break
  return e

/-- A postfix expression. A parenthesised type name here starts a compound
literal (for example the operand of prefix `++`); a cast is not a postfix
expression. -/
partial def postfixExpr : P Expr := do
  if (← isPunct .lparen) && (← startsTypeName (← peekAt 1)) then
    let l ← loc
    advance
    let ty ← typeName
    expectPunct .rparen
    if !(← isPunct .lbrace) then
      failAt l "parse.expected"
        "a cast expression is not allowed here; expected '{' of a compound literal"
    let init ← initList
    return ← postfixOps (.compoundLit l ty init)
  let e ← primary
  postfixOps e

/-- The operand of `sizeof`, `_Alignof` and the like when it may be a
parenthesised type name: returns `.inl ty` for `(type-name)` not followed by
`{`, and otherwise parses a unary expression. -/
partial def typeOrUnary : P (Sum TypeName Expr) := do
  if (← isPunct .lparen) && (← startsTypeName (← peekAt 1)) then
    let l ← loc
    advance
    let ty ← typeName
    expectPunct .rparen
    if (← isPunct .lbrace) then
      let init ← initList
      let e ← postfixOps (.compoundLit l ty init)
      return .inr e
    return .inl ty
  return .inr (← nest unary)

partial def unary : P Expr := do
  let l ← loc
  match ← peek with
  | .punct .inc => advance; return .unary l .preInc (← nest unary)
  | .punct .dec => advance; return .unary l .preDec (← nest unary)
  | .punct .amp => advance; return .unary l .addrOf (← nest castExpr)
  | .punct .star => advance; return .unary l .deref (← nest castExpr)
  | .punct .plus => advance; return .unary l .plus (← nest castExpr)
  | .punct .minus => advance; return .unary l .neg (← nest castExpr)
  | .punct .tilde => advance; return .unary l .bitNot (← nest castExpr)
  | .punct .bang => advance; return .unary l .lognot (← nest castExpr)
  | .punct .ampamp =>
    fail "unsupported.label-address" "the address of a label ('&&label') is not supported"
  | .kw .sizeof =>
    advance
    match ← typeOrUnary with
    | .inl ty => return .sizeofType l ty
    | .inr e => return .sizeofExpr l e
  | .kw .alignof =>
    advance
    expectPunct .lparen "after '_Alignof'"
    let ty ← typeName
    expectPunct .rparen
    return .alignofType l false ty
  | .kw .gnuAlignof =>
    advance
    match ← typeOrUnary with
    | .inl ty => return .alignofType l true ty
    | .inr e => return .alignofExpr l e
  | .kw .extension => advance; return .extension l (← withExt (nest castExpr))
  | .kw .real => advance; return .realImag l false (← nest castExpr)
  | .kw .imag => advance; return .realImag l true (← nest castExpr)
  | _ => postfixExpr

partial def castExpr : P Expr := do
  if (← isPunct .lparen) && (← startsTypeName (← peekAt 1)) then
    let l ← loc
    advance
    let ty ← typeName
    expectPunct .rparen
    if (← isPunct .lbrace) then
      let init ← initList
      postfixOps (.compoundLit l ty init)
    else
      return .cast l ty (← nest castExpr)
  else unary

/-- Precedence climbing for binary operators of precedence at least
`minPrec`. Left-associative chains are built iteratively; their length
counts towards the nesting bound. -/
partial def binary (minPrec : Nat) : P Expr := do
  let mut lhs ← castExpr
  let mut chain := 0
  repeat
    let t ← peek
    match binaryPrec t with
    | some (prec, op) =>
      if prec < minPrec then break
      let l ← loc
      advance
      let rhs ← nest (binary (prec + 1))
      chain := chain + 1
      if (← get).depth + chain ≥ maxNesting then
        fail "parse.too-deeply-nested" s!"expression too deeply nested (the limit is {maxNesting} levels)"
      lhs := .binary l op lhs rhs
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
    return .cond l c t e
  return c

partial def assignExpr : P Expr := do
  let lhs ← condExpr
  match assignOp (← peek) with
  | some op =>
    let l ← loc
    advance
    let rhs ← nest assignExpr
    return .assign l op lhs rhs
  | none => return lhs

partial def expr : P Expr := do
  let mut e ← assignExpr
  let mut chain := 0
  repeat
    if (← isPunct .comma) then
      let l ← loc
      advance
      let r ← assignExpr
      chain := chain + 1
      if (← get).depth + chain ≥ maxNesting then
        fail "parse.too-deeply-nested" s!"expression too deeply nested (the limit is {maxNesting} levels)"
      e := .comma l e r
    else break
  return e

partial def exprList : P (Array Expr) := do
  let mut es := #[← assignExpr]
  while (← tryPunct .comma) do
    es := es.push (← assignExpr)
  return es

partial def constExpr : P Expr := condExpr

-- Initialisers

partial def initList : P (Array InitItem) := do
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
        ds := ds.push (.field dl n)
      else if (← tryPunct .lbracket) then
        let lo ← constExpr
        if (← isPunct .ellipsis) then
          gnuOnly "a range designator"
          advance
          let hi ← constExpr
          expectPunct .rbracket
          ds := ds.push (.range dl lo hi)
        else
          expectPunct .rbracket
          ds := ds.push (.index dl lo)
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
    return .list l (← initList)
  return .expr (← assignExpr)

-- Declarations

partial def structSpec (isUnion : Bool) : P StructSpec := nest do
  let mut attrs ← attributes
  let tag ← match ← peek with
    | .ident n => advance; pure (some n)
    | _ => pure none
  let members ← do
    if (← isPunct .lbrace) then
      advance
      let mut ms := #[]
      repeat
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
          ms := ms.push (.staticAssert sl c m)
        | _ =>
          let fl ← loc
          let member : P StructMember := do
            let specs ← declSpecs false
            if specs.isEmpty then
              fail "parse.expected" s!"expected member declaration, found {describe (← peek)}"
            let mut decls := #[]
            if !(← isPunct .semi) then
              repeat
                let dl ← loc
                let d ← if (← isPunct .colon) then pure none else some <$> declarator false
                let w ← if (← tryPunct .colon) then some <$> constExpr else pure none
                let a ← attributes
                decls := decls.push (.mk dl d w a)
                if !(← tryPunct .comma) then break
            expectPunct .semi "after member declaration"
            return .field fl specs decls
          let m ← if (← tryKw .extension) then withExt member else member
          ms := ms.push m
      if ms.isEmpty then gnuOnly "an empty member list"
      expectPunct .rbrace
      pure (some ms)
    else pure none
  if tag.isNone && members.isNone then
    fail "parse.expected" s!"expected a tag or '\{' after '{if isUnion then "union" else "struct"}'"
  -- Attributes after the closing brace apply to the type.
  if members.isSome then attrs := attrs ++ (← attributes)
  return .mk isUnion attrs tag members

partial def enumSpec : P EnumSpec := nest do
  let attrs ← attributes
  let tag ← match ← peek with
    | .ident n => advance; pure (some n)
    | _ => pure none
  let underlying ← do
    if (← dialect).std == .c23 && (← isPunct .colon) then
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
        let a ← attributes
        let v ← if (← tryPunct .assign) then some <$> constExpr else pure none
        declareName n false
        es := es.push (.mk l n a v)
        if !(← tryPunct .comma) then break
        if (← isPunct .rbrace) then break
      expectPunct .rbrace "to close the enumerator list"
      pure (some es)
    else pure none
  if tag.isNone && enumerators.isNone then
    fail "parse.expected" "expected a tag or '{' after 'enum'"
  return .mk attrs tag underlying enumerators

partial def staticAssertBody : P (Expr × Option StrLit) := do
  advance  -- `_Static_assert`
  expectPunct .lparen "after '_Static_assert'"
  let c ← constExpr
  let msg ← do
    if (← tryPunct .comma) then
      some <$> stringLiteral "as the static assertion message"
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
    let l : Loc := ⟨t.pos⟩
    let storage (s : StorageClass) : P (Array DeclSpec) := do
      if !allowStorage then
        fail "parse.storage-class" "storage-class specifier not allowed here"
      advance
      return specs.push (.storage l s)
    let base (b : BaseTypeSpec) : P (Array DeclSpec) := do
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
      | .bitInt => specs ← base .bitInt; sawType := true
      | .decimalFloat => specs ← base .decimalFloat; sawType := true
      | .autoType => specs ← base .autoType; sawType := true
      | .struct =>
        advance
        specs := specs.push (.type (.struct l (← structSpec false))); sawType := true
      | .union =>
        advance
        specs := specs.push (.type (.struct l (← structSpec true))); sawType := true
      | .enum =>
        advance
        specs := specs.push (.type (.enum l (← enumSpec))); sawType := true
      | .typeof | .typeofUnqual =>
        advance
        let unqual := k == .typeofUnqual
        expectPunct .lparen "after 'typeof'"
        if (← startsTypeName (← peek)) then
          let ty ← typeName
          expectPunct .rparen
          specs := specs.push (.type (.typeofType l unqual ty))
        else
          let e ← nest expr
          expectPunct .rparen
          specs := specs.push (.type (.typeofExpr l unqual e))
        sawType := true
      | .atomic =>
        advance
        if (← isPunct .lparen) then
          advance
          let ty ← typeName
          expectPunct .rparen
          specs := specs.push (.type (.atomic l ty)); sawType := true
        else specs := specs.push (.qual l .atomic)
      | .const => advance; specs := specs.push (.qual l .const)
      | .volatile => advance; specs := specs.push (.qual l .volatile)
      | .restrict => advance; specs := specs.push (.qual l .restrict)
      | .inline => advance; specs := specs.push (.func l .inline)
      | .noreturn => advance; specs := specs.push (.func l .noreturn)
      | .alignas =>
        advance
        expectPunct .lparen "after '_Alignas'"
        if (← startsTypeName (← peek)) then
          let ty ← typeName
          expectPunct .rparen
          specs := specs.push (.alignasType l ty)
        else
          let e ← constExpr
          expectPunct .rparen
          specs := specs.push (.alignasExpr l e)
      | .attribute =>
        for a in ← attributes do specs := specs.push (.attr a)
      | .extension => advance
      | _ => break
    | .ident n =>
      if !sawType && (← isTypedefName n) then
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

/-- Whether `(` at the current position starts a parameter list of an
abstract function declarator (rather than a parenthesised declarator). -/
partial def parenStartsParams : P Bool := do
  let t ← peekAt 1
  if t == .punct .rparen || t == .punct .ellipsis then return true
  match t with
  | .kw .attribute => return false
  | _ => startsDeclSpec t

/-- A declarator. With `abstractOk`, the name may be absent. -/
partial def declarator (abstractOk : Bool) : P Declarator := nest do
  let mut ptrs := #[]
  repeat
    let l ← loc
    if (← tryPunct .star) then
      -- C23 attributes directly after the `*` (C23 6.7.6.1).
      let std ← if (← atStdAttr) then stdAttrSpec else pure #[]
      let (qs, as) ← qualifiers
      ptrs := ptrs.push (.mk l qs (std ++ as))
    else break
  let direct ← directDeclarator abstractOk
  return .mk ptrs direct

partial def directDeclarator (abstractOk : Bool) : P DirectDecl := do
  let l ← loc
  let mut d ← match ← peek with
    | .ident n =>
      advance
      let as ← if (← atStdAttr) then stdAttrSpec else pure #[]
      pure (DirectDecl.name l n as)
    | .punct .lparen =>
      if abstractOk && (← parenStartsParams) then pure .abstract
      else
        advance
        let as ← attributes
        let inner ← declarator abstractOk
        expectPunct .rparen "to close the declarator"
        pure (.paren as inner)
    | t =>
      if abstractOk then pure .abstract
      else fail "parse.expected" s!"expected a declarator, found {describe t}"
  let mut chain := 0
  repeat
    let sl ← loc
    if (← isPunct .lbracket) && !(← atStdAttr) then
      advance
      let isStatic1 ← tryKw .static
      let (qs, _) ← qualifiers
      let isStatic ← if isStatic1 then pure true else tryKw .static
      let size ← do
        if (← isPunct .star) && (← peekAt 1) == .punct .rbracket then
          advance; pure ArraySize.star
        else if (← isPunct .rbracket) then pure .none
        else pure (.expr (← assignExpr))
      expectPunct .rbracket "to close the array declarator"
      let as ← if (← atStdAttr) then stdAttrSpec else pure #[]
      d := .array sl d qs isStatic size as
    else if (← isPunct .lparen) then
      advance
      pushScope
      let ps ← params
      let scope ← popScopeGet
      -- Keep the prototype scope of a declarator that applies directly to a
      -- name: if this declares a function definition, its body sees it.
      if let .name .. := stripParens d then
        modify fun s => { s with defParamScope := some scope }
      expectPunct .rparen "to close the parameter list"
      let as ← if (← atStdAttr) then stdAttrSpec else pure #[]
      d := .func sl d ps as
    else break
    chain := chain + 1
    if (← get).depth + chain ≥ maxNesting then
      fail "parse.too-deeply-nested" s!"declarator too deeply nested (the limit is {maxNesting} levels)"
  return d

/-- A parameter list, after `(`. Runs inside the prototype scope. -/
partial def params : P Params := do
  if (← isPunct .rparen) then return .empty
  if (← isPunct .ellipsis) then
    advance
    if (← dialect).std != .c23 then
      report (← loc) "parse.variadic-without-named"
        "a variadic function needs a named parameter before '...' (before C23)"
    return .prototype #[] true
  -- A K&R identifier list.
  if let .ident n := ← peek then
    if !(← isTypedefName n) then
      let next ← peekAt 1
      if next == .punct .comma || next == .punct .rparen then
        let mut names := #[]
        repeat
          let (l, n) ← expectIdent "in identifier list"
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
    if let some n := declName d then declareName n false
    ps := ps.push (.mk l specs d)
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
  return .mk l specs d

/-- The name declared by a declarator, if any. -/
partial def declName : Declarator → Option String
  | .mk _ d => directName d

partial def directName : DirectDecl → Option String
  | .name _ n _ => some n
  | .abstract => none
  | .paren _ d => declName d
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
  | .paren _ d => definitionParams d
  | _ => none

/-- Remove parentheses that contain no pointer. -/
partial def stripParens : DirectDecl → DirectDecl
  | .paren _ (.mk #[] d) => stripParens d
  | d => d

/-- An optional `asm("name")` label after a declarator. -/
partial def asmLabel : P (Option StrLit) := do
  if (← isKw .asm) then
    advance
    expectPunct .lparen "after 'asm'"
    let s ← stringLiteral "in an asm label"
    expectPunct .rparen
    return some s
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
    let as ← attributes
    declareDeclarator specs d
    let init ← if (← tryPunct .assign) then some <$> initializer else pure none
    out := out.push (.mk l d lbl (lead ++ as) init)
    if !(← tryPunct .comma) then break
    l ← loc
    -- Attributes before a later declarator apply to it (GCC); they are kept
    -- with the declarator's own.
    lead ← attributes
    d ← declarator false
  expectPunct .semi "after declaration"
  return out

/-- A declaration inside a block or `for` (not a function definition).
`lead` holds attributes already read before it. -/
partial def declaration (lead : Array Attribute := #[]) : P Declaration := do
  let l ← loc
  if lead.isEmpty && (← isKw .staticAssert) then
    let (c, m) ← staticAssertBody
    return .staticAssert l c m
  let specs := lead.map DeclSpec.attr ++ (← declSpecs true)
  if (← tryPunct .semi) then return .mk l specs #[]
  let dl ← loc
  let d ← declarator false
  return .mk l specs (← initDeclarators specs d dl)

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
          ops := ops.push (.mk ol name c e)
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
  return .mk l quals template extended sections[0]! sections[1]! clobbers labels

partial def compound : P Stmt := nest do
  let l ← loc
  expectPunct .lbrace
  pushScope
  let items ← blockItems
  popScope
  expectPunct .rbrace "to close the block"
  return .compound l items

/-- Block items up to the closing `}`, with recovery at statement
boundaries. -/
partial def blockItems : P (Array BlockItem) := do
  let mut items := #[]
  repeat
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
        -- next declaration or statement, so it is not lost.
        let t ← peek
        let isStmtKw : Bool := match t with
          | .kw .if | .kw .for | .kw .while | .kw .do | .kw .switch | .kw .return
          | .kw .goto | .kw .break | .kw .continue | .kw .case | .kw .default
          | .kw .asm => true
          | _ => false
        let boundary := startsOnlyDeclaration t || isStmtKw
        if !((← get).pos > m.pos && boundary) then syncStatement m.pos
  return items

partial def blockItem : P BlockItem := do
  let t ← peek
  -- A label (`name:`), even if `name` is a typedef name.
  if let .ident _ := t then
    if (← peekAt 1) == .punct .colon then return .stmt (← statement)
  if t == .kw .staticAssert then return .decl (← declaration)
  if t == .kw .extension then
    -- `__extension__` (possibly repeated) before a declaration or an
    -- expression.
    if (← extensionStartsDecl) then
      while (← isKw .extension) do advance
      return .decl (← withExt declaration)
  if t == .kw .attribute || (← atStdAttr) then
    -- Attributes start either a declaration or an attributed statement.
    -- They are read once and handed to the declaration: re-reading them
    -- could see bindings that their own arguments introduced.
    let as ← attributes
    let isLabel ← do
      if let .ident _ := ← peek then pure ((← peekAt 1) == .punct .colon) else pure false
    if !isLabel && (← startsDeclSpec (← peek)) then
      return .decl (← declaration as)
    return .stmt (← attributedStatement as)
  if (← startsDeclSpec t) then return .decl (← declaration)
  return .stmt (← statement)

/-- At `__extension__`: whether the repeated keyword is followed by a
declaration rather than an expression. -/
partial def extensionStartsDecl : P Bool := do
  let mut k := 1
  while (← peekAt k) == .kw .extension do k := k + 1
  startsDeclSpec (← peekAt k)

/-- The statement after attributes `as`: a null statement, an expression
statement or a labeled statement keeps them; on other statements they are
ignored with a warning, as GCC does. -/
partial def attributedStatement (as : Array Attribute) : P Stmt := do
  let l ← loc
  if (← tryPunct .semi) then return .expr l as none
  let st ← statement
  match st with
  | .expr l' as' e => return .expr l' (as ++ as') e
  | .labeled l' n as' s =>
    -- C23 attributes (before the label) first, then GNU ones (after the
    -- colon), the order in which they are printed.
    let all := as ++ as'
    return .labeled l' n ((all.filter fun | .mk _ _ _ _ std => std) ++
      (all.filter fun | .mk _ _ _ _ std => !std)) s
  | st =>
    if !as.isEmpty then
      warn l "parse.ignored-attribute" "attributes at the beginning of this statement are ignored"
    return st

/-- Skip to the end of the current statement after an error: past the next
`;` at the same brace level, or to (not past) a `}` that closes the
current block. Always makes progress. -/
partial def syncStatement (startPos : Nat) : P Unit := do
  if (← get).pos == startPos then advance
  let mut level := 0
  repeat
    match ← peek with
    | .eof => break
    | .punct .lbrace => level := level + 1; advance
    | .punct .rbrace =>
      if level == 0 then break
      level := level - 1
      advance
      if level == 0 then break
    | .punct .semi =>
      advance
      if level == 0 then break
    | _ => advance

partial def statement : P Stmt := nest do
  let t ← peekTok
  let l : Loc := ⟨t.pos⟩
  match t.kind with
  | .ident n =>
    if (← peekAt 1) == .punct .colon then
      advance; advance
      -- GNU label attributes; C23 attributes after the colon belong to the
      -- statement.
      let as ← attributes (gnuOnly := true)
      return .labeled l n as (← labeledBody)
    exprStatement
  | .kw .case =>
    advance
    let lo ← constExpr
    if (← isPunct .ellipsis) then
      gnuOnly "a case range"
      advance
      let hi ← constExpr
      expectPunct .colon "after case range"
      return .caseRange l lo hi (← labeledBody)
    expectPunct .colon "after case label"
    return .case l lo (← labeledBody)
  | .kw .default =>
    advance
    expectPunct .colon "after 'default'"
    return .default l (← labeledBody)
  | .punct .lbrace => compound
  | .kw .if =>
    advance
    withScope do
      expectPunct .lparen "after 'if'"
      let c ← expr
      expectPunct .rparen "after the condition"
      let th ← withScope statement
      let el ← if (← tryKw .else) then some <$> withScope statement else pure none
      return .if l c th el
  | .kw .switch =>
    advance
    withScope do
      expectPunct .lparen "after 'switch'"
      let e ← expr
      expectPunct .rparen
      return .switch l e (← withScope statement)
  | .kw .while =>
    advance
    withScope do
      expectPunct .lparen "after 'while'"
      let c ← expr
      expectPunct .rparen
      return .while l c (← withScope statement)
  | .kw .do =>
    advance
    withScope do
      let body ← withScope statement
      if !(← tryKw .while) then fail "parse.expected" "expected 'while' after 'do' body"
      expectPunct .lparen
      let c ← expr
      expectPunct .rparen
      expectPunct .semi "after 'do' statement"
      return .doWhile l body c
  | .kw .for =>
    advance
    withScope do
      expectPunct .lparen "after 'for'"
      let init ← do
        if (← tryPunct .semi) then pure ForInit.none
        else if (← startsDeclSpec (← peek)) || (← isKw .staticAssert) then
          pure (.decl (← declaration))
        else if (← isKw .extension) && (← extensionStartsDecl) then
          -- `__extension__` before a declaration, as in a block.
          while (← isKw .extension) do advance
          pure (.decl (← withExt declaration))
        else if (← isKw .attribute) || (← atStdAttr) then
          -- Attributes can only start a declaration here.
          let as ← attributes
          pure (.decl (← declaration as))
        else
          let e ← expr
          expectPunct .semi "in 'for'"
          pure (.expr e)
      let c ← if (← isPunct .semi) then pure none else some <$> expr
      expectPunct .semi "in 'for'"
      let step ← if (← isPunct .rparen) then pure none else some <$> expr
      expectPunct .rparen "after 'for' clauses"
      return .for l init c step (← withScope statement)
  | .kw .goto =>
    advance
    if (← isPunct .star) then
      fail "unsupported.computed-goto" "computed 'goto *' is not supported"
    let (_, n) ← expectIdent "after 'goto'"
    expectPunct .semi "after 'goto'"
    return .goto l n
  | .kw .continue => advance; expectPunct .semi "after 'continue'"; return .continue l
  | .kw .break => advance; expectPunct .semi "after 'break'"; return .break l
  | .kw .return =>
    advance
    let e ← if (← isPunct .semi) then pure none else some <$> expr
    expectPunct .semi "after 'return'"
    return .return l e
  | .kw .asm =>
    advance
    let a ← asmBody l
    expectPunct .semi "after asm statement"
    return .asm a
  | .pragma text => advance; return .pragma l text
  | .punct .semi => advance; return .expr l #[] none
  | .kw .attribute =>
    let as ← attributes
    if (← tryPunct .semi) then return .expr l as none
    fail "parse.expected" "expected ';' after statement attributes"
  | _ =>
    if (← atStdAttr) then
      let as ← stdAttrSpec
      return ← attributedStatement as
    exprStatement

/-- The statement after a label. C17 requires a statement; a declaration
directly after a label is an error before C23. -/
partial def labeledBody : P Stmt := do
  if (← isPunct .rbrace) then
    fail "parse.label-at-end" "a label must be followed by a statement"
  statement

partial def exprStatement : P Stmt := do
  let l ← loc
  let e ← expr
  expectPunct .semi "after expression"
  return .expr l #[] (some e)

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
    | .mk _ _ tmpl false _ _ _ _ => return .asm l tmpl
    | _ => failAt l "parse.file-scope-asm" "file-scope asm cannot have operands"
  | .kw .staticAssert =>
    let (c, m) ← staticAssertBody
    return .decl (.staticAssert l c m)
  | .kw .extension =>
    -- Iterate rather than recurse: the repetition is unbounded.
    while (← isKw .extension) do advance
    withExt externalDecl
  | _ =>
    let specs ← declSpecs true
    if specs.isEmpty then
      -- Without specifiers only an implicit-int declaration can follow; the
      -- elaborator diagnoses it.
      match ← peek with
      | .ident _ | .punct .star | .punct .lparen => pure ()
      | t => fail "parse.expected-declaration" s!"expected a declaration, found {describe t}"
    if (← tryPunct .semi) then return .decl (.mk l specs #[])
    let dl ← loc
    modify fun s => { s with defParamScope := none }
    let d ← declarator false
    let paramScope := (← get).defParamScope
    modify fun s => { s with defParamScope := none }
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
        modify fun s => { s with scopes := s.scopes.set! (s.scopes.size - 1) scope }
      | some (.prototype ps _), none =>
        for p in ps do
          match p with
          | .mk _ _ pd => if let some n := declName pd then declareName n false
      | some (.identList ns), _ => for (_, n) in ns do declareName n false
      | _, _ => pure ()
      let body ← compound
      popScope
      return .func { loc := l, specs, decl := d, krDecls, body }
    return .decl (.mk l specs (← initDeclarators specs d dl))

/-- Before C23, every parameter of a function definition needs a name,
except a lone `void` (C11 6.9.1p5). A lone unnamed parameter whose type is
a typedef name may be `void`; the elaborator checks it. -/
partial def checkParamNames (d : Declarator) : P Unit := do
  let some (.prototype ps _) := definitionParams d | return
  let loneVoid := ps.size == 1 && match ps[0]? with
    | none => false
    | some (ParamDecl.mk _ specs (.mk #[] .abstract)) =>
      specs.all fun
        | .type (.base _ .void) | .type (.typedefName ..) | .qual .. | .attr _ => true
        | _ => false
    | _ => false
  if loneVoid then return
  for p in ps do
    let .mk pl _ pd := p
    if (declName pd).isNone then
      report pl "parse.param-name"
        "omitting a parameter name in a function definition requires C23"

end

/-- Skip to the next external-declaration boundary after an error: past a
`;` or a `}` at brace level 0. Always makes progress. -/
partial def syncExternal (startPos : Nat) : P Unit := do
  if (← get).pos == startPos then advance
  let mut level := 0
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
so the next declaration is not lost; otherwise skip to the next boundary. -/
def recoverExternal (start : Nat) : P Unit := do
  let s ← get
  if s.pos > start && startsOnlyDeclaration (← peek) then return
  syncExternal start

def translationUnit : P TranslationUnit := do
  let mut decls := #[]
  repeat
    if (← peek) == .eof then break
    -- Nothing outside this declaration needs to undo its bindings.
    modify fun s => { s with undo := #[] }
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

/-- Parse a token stream. A stream that does not end in `.eof` (only the
lexer guarantees one) gets an end-of-file token after its last token. -/
def parse (d : Dialect) (toks : Array Token) : TranslationUnit × Array Diagnostic :=
  let toks := match toks.back? with
    | some t => if t.kind == .eof then toks else toks.push { t with kind := .eof }
    | none => #[{ kind := .eof, pos := { file := "<empty>", line := 1, col := 1 } }]
  let s0 : PState := { toks, dialect := d }
  match translationUnit.run s0 with
  | .ok tu s => (tu, s.diags)
  | .error e s => ({ decls := #[] }, s.diags.push e.diag)

/-- Lex and parse preprocessed text. -/
def parseText (d : Dialect) (file text : String) : TranslationUnit × Array Diagnostic :=
  let (toks, lexDiags) := lex d file text
  let ds := lexDiags.map fun ld =>
    Diagnostic.error ld.id ld.message (some ⟨ld.pos, ld.pos⟩)
  let (tu, pds) := parse d toks
  (tu, ds ++ pds)

end LeanCFrontend.Syntax
