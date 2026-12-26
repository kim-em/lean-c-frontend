/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Frontend
import LeanCFrontend.Syntax.Nodes

/-!
# The reconstruction test (PLAN.md, *Source fidelity*)

For every node of a parsed translation unit:

* with the built-in preprocessor, its source text, as pieces
  (`TokenOrigins.pieces`): the pieces are in source order and do not
  overlap (in each file), and they contain exactly its tokens' spelling
  ranges and invocation ranges: each token's own piece
  (`TokenOrigins.unit?`) is inside one of them, in order, and each piece
  starts with its first token's and ends with its last token's. A token
  spelled in a macro's argument at the invocation is inside that
  invocation's range, and an invocation's range starts with the macro's
  name;
* with the external preprocessor, the tokens' ranges in the preprocessed
  text are in order and do not overlap.

An expression, statement or external declaration whose text is *exact*
(`TokenOrigins.exact?`; with the external preprocessor, its range in the
preprocessed text, with no pragma inside it) is re-parsed in its context:
the text, preprocessed with the macros defined as at the node (from the
preprocessor's `InternalCpp.History`), is lexed, and parsed from the same
grammar entry point (`Syntax.reparse`) with the names bound as at the node
(`Syntax.parseLogged`), the same open scopes and the same `__extension__`
state (or a system header's); the result must equal the node, locations
erased. The text is lexed in its context, a system header's or the
program's, as the node's first token was read, and the string literals at
its end as the token after the node is, where GCC 14 reports their
diagnostics (`endSys`, #654).
-/

namespace LeanCFrontend.Reconstruct

open Syntax Std

/-- What the test looked at. -/
structure Stats where
  nodes : Nat := 0
  /-- Nodes whose text has more than one piece. -/
  multiPiece : Nat := 0
  /-- Nodes with a piece that is a macro invocation. -/
  withInvocation : Nat := 0
  /-- Nodes whose pieces come from more than one file. -/
  multiFile : Nat := 0
  exact : Nat := 0
  reparsed : Nat := 0
  deriving Repr, Inhabited

structure Report where
  stats : Stats := {}
  /-- The first failures (at most `maxErrors`). -/
  errors : Array String := #[]
  /-- The number of failures. -/
  failures : Nat := 0
  deriving Inhabited

def maxErrors : Nat := 40

def Report.fail (r : Report) (msg : String) : Report :=
  let msg := if msg.length > 2000 then (msg.take 2000).toString ++ "..." else msg
  { r with failures := r.failures + 1,
           errors := if r.errors.size < maxErrors then r.errors.push msg else r.errors }

def entryOf : NodeRef → Option Entry
  | .expr _ => some .expr
  | .stmt _ => some .stmt
  | .item _ => some .blockItem
  | .externalDecl _ => some .externalDecl
  | _ => none

/-- Whether a re-parsed node is the node (locations never take part in
equality). -/
def same : NodeRef → Reparsed → Bool
  | .expr a, .expr b => a == b
  | .stmt a, .stmt b | .item a, .stmt b => a == b
  | .externalDecl a, .externalDecl b => a == b
  | _, _ => false

/-- The bindings of names after the first `n` entries of a name log
(`ParseLog.nameLog`), replayed forward from an earlier replay. -/
structure NameReplay where
  top : HashMap String Nat := {}
  next : Nat := 0

def NameReplay.upTo (r : NameReplay) (log : Array (String × Nat)) (n : Nat) : NameReplay := Id.run do
  let r := if n < r.next then {} else r
  let start := r.next
  let stop := max start (min n log.size)
  let mut top := r.top
  for i in [start:stop] do
    let (name, v) := log[i]!
    top := if v == 0 then top.erase name else top.insert name (v - 1)
  return { top, next := stop }

/-- The macro table before the `k`-th output entry, replayed forward from
the history's macro log (`InternalCpp.History.macroLog`). -/
structure MacroReplay where
  macros : HashMap String InternalCpp.Macro := {}
  next : Nat := 0
  /-- The output entry it was replayed to. -/
  at_ : Nat := 0

def MacroReplay.upTo (r : MacroReplay) (log : Array (Nat × String × Option InternalCpp.Macro))
    (k : Nat) : MacroReplay := Id.run do
  let r := if k < r.at_ then {} else r
  let mut i := r.next
  let mut macros := r.macros
  while h : i < log.size do
    let (at_, name, m?) := log[i]
    if at_ > k then break
    macros := match m? with
      | some m => macros.insert name m
      | none => macros.erase name
    i := i + 1
  return { macros, next := i, at_ := k }

def where_ (l : Loc) (n : NodeRef) : String := s!"{l.pos}: {n.kind} (tokens {l.first} to {l.last})"

/-- The failures of a report as diagnostics, `internal.reconstruct`. -/
def Report.diagnostics (r : Report) : Array Diagnostic :=
  r.errors.map fun e => Diagnostic.error "internal.reconstruct" e

/-- The bytes `a` to `b` of a file after translation phases 1 and 2, as
the preprocessor reads them: trigraphs replaced (with `trigraphs`), then
line splices removed. -/
def logical (bs : ByteArray) (a b : Nat) (trigraphs : Bool) : ByteArray := Id.run do
  let b := min b bs.size
  let mut t := ByteArray.empty
  let mut i := a
  while i < b do
    let c := bs[i]!
    if trigraphs && c == 63 && i + 2 < b && bs[i + 1]! == 63 then
      let m : UInt8 := match bs[i + 2]!.toNat.toUInt8 with
        | 61 => 35 | 47 => 92 | 39 => 94 | 40 => 91 | 41 => 93 | 33 => 124 | 60 => 123
        | 62 => 125 | 45 => 126 | _ => 0
      if m != 0 then
        t := t.push m; i := i + 3; continue
    t := t.push c; i := i + 1
  let mut out := ByteArray.empty
  let mut j := 0
  while j < t.size do
    let c := t[j]!
    if c == 92 then
      let k := if j + 1 < t.size && t[j + 1]! == 13 then j + 2 else j + 1
      if k < t.size && t[k]! == 10 then
        j := k + 1; continue
    out := out.push c; j := j + 1
  return out

/-- Whether `xs` (logical text, `logical`) from `p` is parenthesized
argument lists that end exactly at its end (more than one when the
expansion names a macro that takes the next, `CAT(A, B)(x)`), or that a
macro written last closes (`_Pragma("..." R)` with `#define R )`): white
space, comments and directive lines (a `#pragma` between the arguments)
skipped, string and character literals read whole. -/
def argsToEnd (xs : ByteArray) (p : Nat) : Bool := Id.run do
  let n := xs.size
  let isWs (c : UInt8) : Bool := c == 32 || c == 9 || c == 10 || c == 13 || c == 11 || c == 12
  let isIdent (c : UInt8) : Bool :=
    (c ≥ 48 && c ≤ 57) || (c ≥ 65 && c ≤ 90) || (c ≥ 97 && c ≤ 122) || c == 95 || c ≥ 128
  let mut i := p
  let mut depth := 0
  let mut lineStart := false
  let mut lastSig : UInt8 := 0
  let mut groups := 0
  while i < n do
    let c := xs[i]!
    if c == 10 then lineStart := true; i := i + 1; continue
    if isWs c then i := i + 1; continue
    if c == 47 && i + 1 < n && xs[i + 1]! == 42 then
      i := i + 2
      while i + 1 < n && !(xs[i]! == 42 && xs[i + 1]! == 47) do i := i + 1
      i := i + 2; continue
    if c == 47 && i + 1 < n && xs[i + 1]! == 47 then
      while i < n && xs[i]! != 10 do i := i + 1
      continue
    if lineStart && c == 35 then
      while i < n && xs[i]! != 10 do i := i + 1
      continue
    lineStart := false
    if depth == 0 && c != 40 then return false
    if c == 34 || c == 39 then
      i := i + 1
      while i < n && xs[i]! != c do
        i := i + (if xs[i]! == 92 then 2 else 1)
      i := i + 1; lastSig := c; continue
    if c == 40 then depth := depth + 1
    if c == 41 then
      depth := depth - 1
      if depth == 0 then groups := groups + 1
    lastSig := c
    i := i + 1
  return (depth == 0 && groups > 0) || (depth > 0 && isIdent lastSig)

/-- The bytes `a` to `b` of a file, as text for messages. -/
def shown (bs : ByteArray) (a b : Nat) : String :=
  let s := String.fromUTF8? (bs.extract a b) |>.getD "<not UTF-8>"
  if s.length > 200 then (s.take 200).toString ++ "..." else s

/-- The nodes of the tree, with each attribute specifier that the parser
read (`ParseLog.specifiers`, also an empty one, each once), and for each
attribute the parentheses of its arguments (`Attribute.args?`); an
attribute not inside a specifier is a failure. -/
def nodesWithParts (r : Report) (tu : TranslationUnit) (toks : Array Token) (plog : ParseLog) :
    Report × Array (Loc × NodeRef) := Id.run do
  let mut r := r
  let specs := plog.specifiers
  let mut out := specs.map fun w => (w, NodeRef.other "attribute specifier")
  for (l, n) in tu.nodes do
    out := out.push (l, n)
    if let .attribute a := n then
      -- The last specifier that starts at or before it.
      let mut lo := 0
      let mut hi := specs.size
      while lo < hi do
        let mid := (lo + hi) / 2
        if specs[mid]!.first ≤ l.first then lo := mid + 1 else hi := mid
      -- Specifiers do not nest, but one can follow another inside an
      -- attribute's arguments only through an expression: look back.
      let mut found := false
      let mut k := lo
      while k > 0 && !found do
        k := k - 1
        let w := specs[k]!
        if w.first ≤ l.first && l.last ≤ w.last then found := true
        else if w.last < l.first then break
      if !found then r := r.fail s!"{where_ l n}: no specifier found around it"
      match a, a.args? toks with
      | .mk _ _ _ .none _, _ => pure ()
      | _, some p => out := out.push (p, .other "attribute arguments")
      | _, none => r := r.fail s!"{where_ l n}: the parentheses of its arguments are not found"
  return (r, out)

/-- Whether the end of a node's text, the tokens to `last`, is in a system
header for the string literals at its end (`Syntax.lex`'s `endSys`): as
the token after the node and the literals (and the pragmas the parser
ignores) after it is, where GCC 14 reports their diagnostics, by `sys`
(#634, #654). A string literal of the program followed by a system
header's first token is read with a system header's rules, which its text
alone does not tell. -/
def endSys (toks : Array Token) (last : Nat) (sys : Token → Bool) : Option Bool := Id.run do
  let mut u := last + 1
  while u < toks.size && Syntax.lex.concatenated toks[u]!.kind do u := u + 1
  return toks[u]?.map sys

/-- Re-parse the tokens of a node's text and compare with the node. -/
def reparseCheck (d : Dialect) (r : Report) (l : Loc) (n : NodeRef) (e : Entry)
    (toks : Array Token) (top : HashMap String Nat) (ctx : Context) (ext : Bool) (text : String) :
    Report :=
  match reparse d toks e top ctx.scopes ext with
  | .error dg => r.fail s!"{where_ l n}: its text does not re-parse ({dg.render}): {text}"
  | .ok x =>
    if same n x then { r with stats := { r.stats with reparsed := r.stats.reparsed + 1 } }
    else r.fail s!"{where_ l n}: its text re-parses to another node: {text}"

/-- The nodes checked token by token. -/
def small : Nat := 256

/-- A node's pieces are in order, without overlap, in each reading of
each file (`SourcePiece.inclusion`: an X-macro header read twice in one
initialiser is two readings). -/
def checkOrder (r : Report) (l : Loc) (n : NodeRef) (ps : Array SourcePiece) : Report := Id.run do
  let mut lastStop : HashMap (Nat × Nat) Nat := {}
  for p in ps do
    if p.stop ≤ p.start then return r.fail s!"{where_ l n}: an empty piece {reprStr p}"
    let key := (p.fileId, p.inclusion)
    if let some s := lastStop.get? key then
      if p.start < s then
        return r.fail s!"{where_ l n}: its pieces are not in source order, or overlap: {reprStr ps}"
    lastStop := lastStop.insert key p.stop
  return r

/-- The checks of the pieces of one node (see the module doc). `units` are
the tokens' own pieces. -/
def checkPieces (r : Report) (l : Loc) (n : NodeRef) (toks : Array Token)
    (units : Array (Option SourcePiece)) (ps : Array SourcePiece) (order := true) : Report := Id.run do
  -- In order, without overlap, in each file.
  let mut r := if order then checkOrder r l n ps else r
  -- Each token's own piece is in the next piece, in order, and each piece
  -- is exactly the union of the tokens' pieces in it.
  let inside (p u : SourcePiece) : Bool :=
    p.fileId == u.fileId && p.inclusion == u.inclusion && p.start ≤ u.start && u.stop ≤ p.stop &&
      (match p.kind, u.kind with
       | .spelled, .spelled => true
       | a, b => a == b)
  -- A token stays in the current piece only if it also follows the
  -- previous token there (or shares its invocation): a header read twice
  -- gives a later piece inside an earlier one of the same file.
  let follows (prev? : Option SourcePiece) (u : SourcePiece) : Bool :=
    match prev? with
    | none => true
    | some v => v == u || v.stop ≤ u.start
  let mut j := 0
  let mut lo := 0
  let mut hi := 0
  let mut seen := false
  let mut prev? : Option SourcePiece := none
  for i in [l.first:l.last + 1] do
    let some t := toks[i]? | return r.fail s!"{where_ l n}: no token {i}"
    if t.kind == .eof then continue
    let some u := units[i]?.join | return r.fail s!"{where_ l n}: token {i} has no source range"
    while j < ps.size && !(inside ps[j]! u && (!seen || follows prev? u)) do
      if !seen then return r.fail s!"{where_ l n}: piece {j} contains no token: {reprStr ps}"
      if ps[j]!.start != lo || ps[j]!.stop != hi then
        return r.fail s!"{where_ l n}: piece {j} is not its tokens' ranges: {reprStr ps[j]!}"
      j := j + 1
      seen := false
    if j == ps.size then
      return r.fail s!"{where_ l n}: token {i}'s range {reprStr u} is in none of the pieces after the previous token's: {reprStr ps}"
    if !seen then
      lo := u.start; hi := u.stop; seen := true
    else
      lo := min lo u.start; hi := max hi u.stop
    prev? := some u
  if !seen || j + 1 != ps.size then
    return r.fail s!"{where_ l n}: the pieces after piece {j} contain no token: {reprStr ps}"
  if ps[j]!.start != lo || ps[j]!.stop != hi then
    return r.fail s!"{where_ l n}: piece {j} is not its tokens' ranges: {reprStr ps[j]!}"
  return r

/-- Whether a macro reads a parenthesized operand: a function-like macro,
`_Pragma` and the `__has_*` operators. -/
def readsOperand (m : InternalCpp.Macro) : Bool :=
  m.fnLike || match m.builtin with
    | .pragma | .hasInclude | .hasIncludeNext | .hasEmbed | .hasAttribute | .hasCAttribute
    | .hasCppAttribute | .hasBuiltin | .hasFeature | .hasExtension => true
    | _ => false

/-- For each macro name, when it was (re)defined or removed, and whether it
then read an operand (`readsOperand`; false when removed), in order. -/
def operandIndex (log : Array (Nat × String × Option InternalCpp.Macro)) :
    HashMap String (Array (Nat × Bool)) :=
  log.foldl (init := {}) fun m (k, name, m?) =>
    let a := (m.get? name).getD #[]
    let m := m.erase name
    m.insert name (a.push (k, (m?.map readsOperand).getD false))

/-- Whether the macro `name` read an operand at the output entry `k`. -/
def readsOperandAt (ix : HashMap String (Array (Nat × Bool))) (name : String) (k : Nat) : Bool := Id.run do
  let some evs := ix.get? name | return false
  let mut lo := 0
  let mut hi := evs.size
  while lo < hi do
    let mid := (lo + hi) / 2
    if evs[mid]!.1 ≤ k then lo := mid + 1 else hi := mid
  return lo > 0 && evs[lo - 1]!.2

/-- The checks of each token on its own, with the built-in preprocessor:
every token has a source range; an invocation's range starts with the
macro's name and, independently of the pieces, ends where its operand does:
for a macro that reads one, at the `)` that closes it (`argsToEnd`), and
for another, at its name or at a `)`; a token spelled in an argument at the
invocation (whose record is an argument record that it reached directly)
is inside the invocation's range. -/
def checkTokens (r : Report) (o : TokenOrigins) (toks : Array Token)
    (units : Array (Option SourcePiece)) (h : InternalCpp.History) : Report := Id.run do
  let mut r := r
  let mut named : HashSet Nat := {}
  let ops := operandIndex h.macroLog
  let tri := h.cfg.trigraphs
  for i in [0:toks.size] do
    let t := toks[i]!
    if t.kind == .eof then continue
    let some u := units[i]!
      | r := r.fail s!"{t.pos}: token {i} has no source range"; continue
    match u.kind with
    | .invocation m rec_ =>
      if !named.contains rec_ then
        named := named.insert rec_
        if let some bs := h.sources.get? u.file then
          if u.stop > bs.size then r := r.fail s!"{t.pos}: the range of an invocation of {m} ends after its file"
          let name := m.toUTF8
          let xs := logical bs u.start u.stop tri
          -- (A name spelled with a universal character name is not
          -- compared.)
          let plain := !xs.toList.contains 92
          if plain && xs.extract 0 name.size != name then
            r := r.fail s!"{t.pos}: the range of an invocation of {m} starts with '{shown bs u.start (u.start + name.size)}'"
          else if plain then
            let k := t.pp - 1
            let rest := xs.extract name.size xs.size
            let ok := if readsOperandAt ops m k then argsToEnd rest 0
              else
                let sig := rest.toList.filter fun c => !(c == 32 || c == 9 || c == 10 || c == 13)
                match sig.getLast? with
                | none => true
                | some c => c == 41 || (c ≥ 48 && c ≤ 57) || (c ≥ 65 && c ≤ 90) || (c ≥ 97 && c ≤ 122) || c == 95
            if !ok then
              r := r.fail s!"{t.pos}: the range of an invocation of {m} does not end where its operand does: '{shown bs u.start u.stop}'"
      -- A token spelled in an argument, where the macro was invoked.
      let e := o.exp t
      if let some x := o.prov.records[e]? then
        if x.arg && x.inner == 0 then
          if let some sp := o.spelling? t then
            if sp.origin == .spelled && sp.file == u.file && x.parent == 0 &&
                (sp.start < u.start || u.stop < sp.stop) then
              r := r.fail s!"{t.pos}: token {i}, spelled in an argument of {m}, is outside its invocation's range"
    | _ => pure ()
  return r

/-- The reconstruction test with the built-in preprocessor. `o` must have
its history (`InternalCpp.Config.history`) for the re-parse. -/
def checkBuiltin (d : Dialect) (tu : TranslationUnit) (toks : Array Token) (plog : ParseLog)
    (o : TokenOrigins) : Report := Id.run do
  let x := o.index toks
  let units := x.units
  let some h := o.prov.history
    | return ({} : Report).fail "the built-in preprocessor kept no history for the re-parse"
  let sources := h.sources
  let (r0, nodes) := nodesWithParts (checkTokens {} o toks units h) tu toks plog
  let mut r := r0
  -- The whole stream, as one node: its pieces (the index's) contain
  -- exactly its tokens' own pieces, in order. Every node's pieces are
  -- those pieces, the first and last cut at its ends, so they contain
  -- exactly its tokens' too; each node's are checked to be in source order
  -- without overlap, in each file (a header read twice makes the whole
  -- stream's pieces of that file go back). Nodes of fewer than `small`
  -- tokens are also checked on their own, token by token, with
  -- `TokenOrigins.pieces`, which must give the index's pieces.
  let last := toks.size - 1 - (if (toks.back?.map (·.kind == .eof)).getD false then 1 else 0)
  if toks.size > 1 then
    let all : Loc := { pos := default, first := 0, last }
    match x.pieces 0 last with
    | some ps => r := checkPieces r all (.other "translation unit") toks units ps (order := false)
    | none => r := r.fail "a token has no provenance"
  let mut cands : Array (Loc × NodeRef × Entry × SourcePiece) := #[]
  for (l, n) in nodes do
    r := { r with stats := { r.stats with nodes := r.stats.nodes + 1 } }
    let some ps := x.pieces l.first l.last
      | r := r.fail s!"{where_ l n}: a token has no provenance"; continue
    if l.last < l.first + small then
      let ps' := o.pieces toks l.first l.last
      if ps' != some ps then
        r := r.fail s!"{where_ l n}: TokenOrigins.pieces gives {reprStr ps'}, the index {reprStr ps}"
    let st := r.stats
    let files := (ps.map (·.fileId)).toList.eraseDups.length
    r := { r with stats := { st with multiPiece := st.multiPiece + (if ps.size > 1 then 1 else 0),
                                     withInvocation := st.withInvocation +
                                       (if ps.any (·.kind matches .invocation ..) then 1 else 0),
                                     multiFile := st.multiFile + (if files > 1 then 1 else 0) } }
    if l.last < l.first + small then r := checkPieces r l n toks units ps
    else r := checkOrder r l n ps
    if let some p := x.exact? l.first l.last then
      r := { r with stats := { r.stats with exact := r.stats.exact + 1 } }
      if let some e := entryOf n then cands := cands.push (l, n, e, p)
  cands := cands.qsort fun a b => a.1.first < b.1.first
  let mut names : NameReplay := {}
  let mut macros : MacroReplay := {}
  for (l, n, e, p) in cands do
    let t := toks[l.first]!
    let ctxN := plog.ctxAt[l.first]?.getD 0
    if ctxN == 0 then r := r.fail s!"{where_ l n}: its first token was not consumed"; continue
    let ctx := Context.unpack ctxN
    names := names.upTo plog.nameLog ctx.names
    -- The macros as at the node: the macro table changes before its first
    -- token was written.
    let k := t.pp - 1
    macros := macros.upTo h.macroLog k
    let some bs := sources.get? p.file
      | r := r.fail s!"{where_ l n}: the contents of {p.file} are not known"; continue
    let frag := bs.extract p.start p.stop
    let shownText := shown bs p.start p.stop
    -- A token's context for its literals' escapes is its expansion site's
    -- (`Syntax.lex`'s `sites`): the text is read as a system header's when
    -- the node's first token was read in one, and the end of the text as
    -- the token after the node is (#654).
    let siteSys (u : Token) : Bool :=
      if u.pp == 0 then u.sysHeader else ((o.prov.site? (u.pp - 1)).map (·.2)).getD u.sysHeader
    let sys := if t.pp == 0 then t.sysFile else siteSys t
    let some text := InternalCpp.preprocessFragment h.cfg macros.macros p.file frag sys
      | r := r.fail s!"{where_ l n}: its text does not preprocess: {shownText}"; continue
    let (ts, lds) := Syntax.lex d p.file text (endSys := endSys toks l.last siteSys)
    if let some ld := lds[0]? then
      r := r.fail s!"{where_ l n}: its text does not lex ({ld.message}): {shownText}"; continue
    r := reparseCheck d r l n e ts names.top ctx (ctx.ext || t.sysHeader) shownText
  return r

/-- The reconstruction test with the external preprocessor: the ranges in
the preprocessed text `text`. -/
def checkExternal (d : Dialect) (tu : TranslationUnit) (toks : Array Token) (plog : ParseLog)
    (text : String) : Report := Id.run do
  let bs := text.toUTF8
  let mut r : Report := {}
  -- The tokens' ranges, in order and without overlap; and the pragmas
  -- before each token, to find the nodes with one inside.
  let mut prev := 0
  let mut pragmas : Array Nat := Array.mkEmpty (toks.size + 1)
  let mut np := 0
  for i in [0:toks.size] do
    let t := toks[i]!
    pragmas := pragmas.push np
    if t.kind matches .pragma _ then np := np + 1
    if t.kind == .eof then continue
    if t.stop ≤ t.start || t.start < prev || t.stop > bs.size then
      r := r.fail s!"{t.pos}: token {i}'s range {t.start} to {t.stop} is not after the previous token's"
    prev := t.stop
  pragmas := pragmas.push np
  let (r0, nodes) := nodesWithParts r tu toks plog
  r := r0
  let mut cands : Array (Loc × NodeRef × Entry) := #[]
  for (l, n) in nodes do
    r := { r with stats := { r.stats with nodes := r.stats.nodes + 1 } }
    if l.last < l.first || l.last ≥ toks.size then
      r := r.fail s!"{where_ l n}: not a span of the tokens"; continue
    if pragmas[l.last + 1]! == pragmas[l.first]! then
      r := { r with stats := { r.stats with exact := r.stats.exact + 1 } }
      if let some e := entryOf n then cands := cands.push (l, n, e)
  cands := cands.qsort fun a b => a.1.first < b.1.first
  let mut names : NameReplay := {}
  for (l, n, e) in cands do
    let t := toks[l.first]!
    let ctxN := plog.ctxAt[l.first]?.getD 0
    if ctxN == 0 then r := r.fail s!"{where_ l n}: its first token was not consumed"; continue
    let ctx := Context.unpack ctxN
    names := names.upTo plog.nameLog ctx.names
    let a := t.start
    let b := toks[l.last]!.stop
    let slice := String.fromUTF8? (bs.extract a b) |>.getD ""
    -- The text starts in the first token's context, by the line markers,
    -- and ends in the next token's (#654).
    let (ts, lds) := Syntax.lex d t.pos.file slice (sysHeader := t.sysHeader)
      (endSys := endSys toks l.last (·.sysHeader))
    if let some ld := lds[0]? then
      r := r.fail s!"{where_ l n}: its text does not lex ({ld.message}): {shown bs a b}"; continue
    r := reparseCheck d r l n e ts names.top ctx (ctx.ext || t.sysHeader) (shown bs a b)
  return r

/-- The reconstruction test of a parsed unit: with the built-in
preprocessor (`builtin`), from its provenance `origins?`, which it must
have; with the external one, from the preprocessed text `text`. -/
def check (d : Dialect) (builtin : Bool) (tu : TranslationUnit) (toks : Array Token)
    (plog : ParseLog) (origins? : Option TokenOrigins) (text : String) : Report :=
  if builtin then
    match origins? with
    | some o => checkBuiltin d tu toks plog o
    | none => ({} : Report).fail "the built-in preprocessor gave no provenance"
  else checkExternal d tu toks plog text

end LeanCFrontend.Reconstruct
