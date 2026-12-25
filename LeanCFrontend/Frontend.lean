/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Preprocess.External
import LeanCFrontend.Preprocess.Internal
import LeanCFrontend.Syntax.Parser
import LeanCFrontend.Syntax.Nodes
import LeanCFrontend.Elab.Decl
import LeanCFrontend.Util.Str
import LeanCFrontend.Util.Sort
import LeanCFrontend.Util.Sha256

/-!
# The frontend driver

Preprocessing, followed by the later phases. Until the parser exists
(milestone 2), only translation units that are empty after preprocessing
are accepted.
-/

namespace LeanCFrontend

/-- Whether a line of preprocessed text is a line marker, in the form the
host preprocessor writes it: in column 1, `# `, a decimal line number, and
then either the end of the line or a space and a `"`-quoted file name,
optionally followed by flags (each a space and digits). A `#` produced by
macro expansion is never written in column 1, so it is not a marker. -/
def isLineMarker (line : String) : Bool :=
  let isDigits (cs : List Char) := !cs.isEmpty && cs.all Char.isDigit
  -- A quoted name: `"`, then characters with `\` escapes, then `"`; returns
  -- what follows the closing quote.
  let rec quoted : List Char → Option (List Char)
    | '\\' :: _ :: cs => quoted cs
    | '"' :: cs => some cs
    | _ :: cs => quoted cs
    | [] => none
  let flags : List Char → Bool
    | [] => true
    | ' ' :: cs => ((String.ofList cs).splitOn " ").all fun f => isDigits f.toList
    | _ => false
  -- Every other line is rejected before it is decoded: a line can be as long
  -- as the whole preprocessed text (a string literal of many megabytes).
  if !line.startsWith "# " then false else
  match (Str.trimRight line).toList with
  | '#' :: ' ' :: cs =>
    let (num, rest) := cs.span Char.isDigit
    isDigits num && match rest with
      | [] => true
      | ' ' :: '"' :: name => match quoted name with
        | some after => flags after
        | none => false
      | _ => false
  | _ => false

/-- Whether a line of preprocessed text carries no tokens: blank, or a
line marker. -/
def isTokenFreeLine (line : String) : Bool :=
  line.all (fun c => c == ' ' || c == '\t' || c == '\r' || c == '\x0b' || c == '\x0c') ||
    isLineMarker line

/-- Whether preprocessed text is an empty translation unit. The lines are
views into `text`, and only line markers are copied, so a long line costs no
memory. -/
def isEmptyTranslationUnit (text : String) : Bool := Id.run do
  for line in text.split '\n' do
    let blank := line.all fun c => c == ' ' || c == '\t' || c == '\r' || c == '\x0b' || c == '\x0c'
    if !blank && !(line.startsWith "# " && isLineMarker line.toString) then return false
  return true

/-- Where the tokens of the lexed text came from: the built-in
preprocessor's provenance, and for each token produced by macro
replacement (pragma tokens apart), by its position's file and offset
(`SrcPos.offset`, which identify the token in the unit), its index among
the preprocessor's output entries, for the diagnostics' expansion notes. The records of the invocations that are not in a token's
expansion record (`InternalCpp.Provenance.direct`), the directives of
each file, and the tokens by position (`byPos`, only diagnostics need it,
#539) are indexed when first needed. -/
structure TokenOrigins where
  prov : InternalCpp.Provenance
  byPos : Thunk (Std.HashMap (String × Nat) Nat) := Thunk.mk fun _ => {}
  /-- The output entry of each `InternalCpp.Provenance.direct` record. -/
  direct : Thunk (Std.HashMap Nat Nat) := Thunk.mk fun _ => {}
  /-- For each physical file (`InternalCpp.Tok.ofile`), where its directives
  start, sorted. -/
  dirs : Thunk (Std.HashMap Nat (Array Nat)) := Thunk.mk fun _ => {}
  /-- For each physical file, the changes of its reading
  (`InternalCpp.Provenance.incls`): the entry from which on, and the
  reading, in order. -/
  incls : Thunk (Std.HashMap Nat (Array (Nat × Nat))) := Thunk.mk fun _ => {}

instance : Inhabited TokenOrigins := ⟨{ prov := default }⟩

/-- The elements of `xs` grouped by key, in order. Each group's array is
taken out of the map before it grows, so that it is not copied. -/
def groupBy {α β : Type} (xs : Array α) (f : α → Nat × β) : Std.HashMap Nat (Array β) :=
  xs.foldl (init := {}) fun m x =>
    let (key, v) := f x
    let a := (m.get? key).getD #[]
    let m := m.erase key
    m.insert key (a.push v)

/-- The origins of the tokens lexed with the provenance `prov`, with the
indices built when first needed. -/
def TokenOrigins.ofProvenance (prov : InternalCpp.Provenance) (byPos : Thunk (Std.HashMap (String × Nat) Nat)) :
    TokenOrigins :=
  { prov, byPos,
    direct := Thunk.mk fun _ => prov.direct.foldl (init := {}) fun m (k, r) => m.insert k r,
    dirs := Thunk.mk fun _ => groupBy prov.dirs (fun d => (d % 16777216, d / 16777216))
      |>.fold (init := {}) fun acc f offs => acc.insert f (ArraySort.mergeSortBy (· < ·) offs),
    incls := Thunk.mk fun _ => groupBy prov.incls fun (k, f, i) => (f, (k, i)) }

/-- The outcome of running the frontend on a file. -/
structure FrontendResult where
  diagnostics : Array Diagnostic
  /-- The syntax tree, when preprocessing succeeded. -/
  tu : Option Syntax.TranslationUnit
  /-- Files flagged as system headers by the preprocessor. -/
  systemFiles : Std.HashSet String := {}
  /-- The tokens that the tree's locations index (`Syntax.Loc.first`,
  `Syntax.Loc.last`; see `Syntax.parseFull`). -/
  tokens : Array Syntax.Token := #[]
  /-- With the built-in preprocessor, the provenance of the tokens
  (`TokenOrigins.spelling?`). -/
  origins : Option TokenOrigins := none

/-- How a file is named in messages: `-` is the standard input. -/
def displayName (file : String) : String := if file == "-" then "<stdin>" else file

/-- Preprocess a file. The text is present when preprocessing succeeded;
with the built-in preprocessor it comes with the provenance of its tokens
(their exact columns and expansion chains). The environment comes from
`ExternalCpp.probeChecked`, for the target of `opts`. Without `track` the
built-in preprocessor records no provenance (none is returned); with
`history` the provenance has its `InternalCpp.History`, for the
reconstruction test. -/
def preprocessFull (env : ExternalCpp.CheckedEnv) (opts : Options) (file : String)
    (track : Bool := true) (history := false) :
    IO (Array Diagnostic × Option (String × Option InternalCpp.Provenance)) := do
  if opts.cpp == .internal then
    -- The same guard as `ExternalCpp.run`: the search list was probed and
    -- checked for the target record, the host compiler and the dialect of
    -- the options.
    if let some d := env.mismatch? opts then return (#[d], none)
    let r ← InternalCpp.run env.env opts file (track := track) (history := history)
    return (r.diagnostics, if r.ok then some (r.text, r.provenance) else none)
  let r ← ExternalCpp.run env opts file
  return (r.diagnostics, if r.ok then some (r.text, none) else none)

/-- Preprocess a file only. The text is present when preprocessing
succeeded. The environment comes from `ExternalCpp.probeChecked`, for the
target of `opts`. No provenance is recorded: the text is all that is kept. -/
def preprocessFile (env : ExternalCpp.CheckedEnv) (opts : Options) (file : String) :
    IO (Array Diagnostic × Option String) := do
  let (ds, r) ← preprocessFull env opts file (track := false)
  return (ds, r.map (·.1))


/-- Lex preprocessed text. With the built-in preprocessor's provenance,
each token that is one of its output tokens gets its exact column
(`InternalCpp.Provenance.cols`: the column of its spelling, or of the
outermost macro name for a token produced by macro replacement) instead of
its column in the text, and its index in the provenance (`Token.pp`), which
gives its spelling range and its expansion record
(`TokenOrigins.spelling?`, `TokenOrigins.exp`); the origins of the tokens
are returned so that diagnostics can be given expansion notes
(`TokenOrigins.annotate`).

This is the handoff of the built-in preprocessor's tokens to the parser:
the text is lexed again, as the external preprocessor's is, so that both
give the parser the same tokens, and the provenance of each output token
is joined to the token lexed at its place in the text (its offset and
length, `InternalCpp.Provenance.outs`). Where the lexer reads the text
differently from the preprocessor, the tokens concerned get no provenance,
and the others are unaffected. (A pp-number that is no constant, `08` or
`1\u00e9`, is an error, and a token all the same, `Syntax.errorConstant`,
joined to its output token.) A lexer diagnostic
about an output token, whether or not the lexer made a token of it (a
stray character), has that token's column and expansion chain
(`Syntax.LexDiag.pp`). -/
def lexPreprocessed (d : Dialect) (name text : String) (prov? : Option InternalCpp.Provenance) :
    Array Syntax.Token × Array Syntax.LexDiag × Option TokenOrigins := Id.run do
  let some prov := prov? |
    let (toks, lexDiags) := Syntax.lex d name text
    return (toks, lexDiags, none)
  let (toks, lexDiags) := Syntax.lex d name text prov.cols prov.outs (sites := prov.sites) (ends := prov.ends)
  -- A diagnostic inside an output token (`LexDiag.pp`, not at its start)
  -- is at the token's column, which is exact (that of the outermost macro
  -- name for a token produced by macro replacement), where a place inside
  -- the token's text need not be: the text has no splice or trigraph that
  -- the spelling has, nor the place of the macro (#625). (The lexer gives
  -- none now: it reports an escape in a literal at a token's start,
  -- `Syntax.lex`.)
  let lexDiags := lexDiags.map fun ld => Id.run do
    if ld.pp == 0 then return ld
    let k := ld.pp - 1
    let col := prov.cols[k]?.getD 0
    if prov.outs[k]! / 16777216 == ld.start || col == 0 then return ld
    return { ld with pos := { ld.pos with col } }
  -- Every output token is on its own presumed line in the text: the
  -- writer starts a new line for a token on a later line than the one
  -- written, also one right after a spliced token, which GCC writes on
  -- that token's line (#628), and writes a line marker before one on an
  -- earlier line (after a `#line` in an invocation's arguments, #642;
  -- `InternalCpp.Writer.token`), so the text gives each its line.
  -- A diagnostic other than about a literal at the start of a pp-number or
  -- other character spelled in a macro's arguments
  -- (`InternalCpp.Provenance.written`) is where it is written, as GCC 14
  -- reports it (#642). Both are in text order.
  -- So is the diagnostic of such a constant with a GNU spelling, which
  -- the parser reports (`Token.writtenAt`).
  let (toks, lexDiags) := if prov.written.isEmpty then (toks, lexDiags) else Id.run do
    let ws := prov.written
    let mut ds := lexDiags
    let mut j := 0
    for i in [0:ds.size] do
      let d := ds[i]!
      if d.pp == 0 || d.lit || prov.outs[d.pp - 1]! / 16777216 != d.start then continue
      while j < ws.size && ws[j]!.1 + 1 < d.pp do j := j + 1
      if let some (k, line, col) := ws[j]? then
        if k + 1 == d.pp then ds := ds.set! i { d with pos := { d.pos with line, col } }
    let mut ts := toks
    j := 0
    for i in [0:ts.size] do
      let t := ts[i]!
      if t.pp == 0 || t.gnuOnly.isNone || !(t.kind matches .int _ || t.kind matches .float _) then continue
      while j < ws.size && ws[j]!.1 + 1 < t.pp do j := j + 1
      if let some (k, line, col) := ws[j]? then
        if k + 1 == t.pp then ts := ts.set! i { t with writtenAt := some (line, col) }
    return (ts, ds)
  -- A diagnostic about a literal (`LexDiag.lit`) at the start of an
  -- output token produced by an invocation that ends at a `)` in the
  -- file, at a character constant or the token after a string literal, is
  -- there (`InternalCpp.Provenance.ends`), as GCC 14 reports it, as
  -- `Syntax.lex` gives such tokens their place (`Token.litAt`, #634). Both
  -- are in text order, as the runs are.
  let lexDiags := if prov.ends.isEmpty then lexDiags else Id.run do
    let ends := prov.ends
    let mut ds := lexDiags
    let mut j := 0
    for i in [0:ds.size] do
      let d := ds[i]!
      if d.pp == 0 || !d.lit || prov.outs[d.pp - 1]! / 16777216 != d.start then continue
      while j < ends.size && ends[j]!.2.1 + 1 < d.pp do j := j + 1
      if let some (k0, _, line, col) := ends[j]? then
        if k0 + 1 ≤ d.pp then ds := ds.set! i { d with pos := { d.pos with line, col } }
    return ds
  let byPos := Thunk.mk fun _ => Id.run do
    let mut byPos : Std.HashMap (String × Nat) Nat := {}
    for t in toks do
      -- A pragma token gets no expansion notes, as before it had a provenance.
      if t.pp != 0 && prov.exps[t.pp - 1]! != 0 && !(t.kind matches .pragma _) then
        byPos := byPos.insert (t.pos.file, t.pos.offset) (t.pp - 1)
    for ld in lexDiags do
      if ld.pp != 0 && prov.exps[ld.pp - 1]! != 0 then
        byPos := byPos.insert (ld.pos.file, ld.pos.offset) (ld.pp - 1)
    return byPos
  return (toks, lexDiags, some (TokenOrigins.ofProvenance prov byPos))

/-- A token's spelling range (`InternalCpp.Provenance.spelling?`). -/
def TokenOrigins.spelling? (o : TokenOrigins) (t : Syntax.Token) : Option InternalCpp.SpellRange :=
  if t.pp == 0 then none else o.prov.spelling? (t.pp - 1)

/-- A token's macro-expansion record (0: no macro produced it), whose chain
is `InternalCpp.Provenance.expansions`. -/
def TokenOrigins.exp (o : TokenOrigins) (t : Syntax.Token) : Nat :=
  if t.pp == 0 then 0 else o.prov.exps[t.pp - 1]?.getD 0

/-- The provenance of a declaration whose identifier is the token `t`
(`Ast.DeclProvenance`), with the digests of the physical files computed so
far, by source of bytes. With the built-in preprocessor's provenance, the system
context and the file are those of the token's expansion site
(`InternalCpp.Provenance.site?`); otherwise, and for a token the lexer read
differently from the preprocessor, they come from the line markers: the
flag of the one before the token. `known` gives the digests already
computed of the files read through the host, by name (`declSource`). -/
def tokenProvenance (o? : Option TokenOrigins) (known : String → Option String)
    (digests : Std.HashMap Nat (Option String))
    (t : Syntax.Token) : Ast.DeclProvenance × Std.HashMap Nat (Option String) :=
  -- The flag of the line marker that governs the token (the last one
  -- before it), whatever an earlier marker said of the file.
  let fromMarkers : Ast.DeclProvenance := { system := t.sysHeader, origin := .marker }
  match o? with
  | none => (fromMarkers, digests)
  | some o =>
    if t.pp == 0 then (fromMarkers, digests) else
    match o.prov.site? (t.pp - 1) with
    | none => (fromMarkers, digests)
    | some (src, sys) =>
      let (h, digests) := match digests.get? src with
        | some h => (h, digests)
        | none =>
          let h := match o.prov.sources[src]? with
            | some (name, some b) =>
              -- `known` names files read through the host, not the main
              -- file's buffer (source 0), which may share a name with one.
              match if src == 0 then none else known name with
              | some h => h
              | none => Sha256.hexDigest b
            | _ => none
          (h, digests.insert src h)
      ({ system := sys, origin := .include, sha256 := h }, digests)

/-- What typing reads to give the declarations of a tree parsed from the
tokens `toks` their scopes and provenance (`Elab.DeclSource`,
`Ast.DeclLoc.scopeStart`, `scopeEnd`, `provenance`), as it declares each:
the tokens, and with `provenance`, the provenance of a declaration from
the token of its identifier and the built-in preprocessor's provenance
`o?` (`tokenProvenance`). Each source of bytes (the main file's buffer, or
a file read through the host) is hashed once, and only one with a
declaration, unless `known` gives the SHA-256 of the bytes the
preprocessor read through its host under that name (a pinned run's record
has them, `Pinned.run`). -/
def declSource (toks : Array Syntax.Token) (o? : Option TokenOrigins)
    (known : String → Option String := fun _ => none) (provenance : Bool := true) : Elab.DeclSource :=
  { tokens := toks, provenance? := if provenance then some (tokenProvenance o? known) else none }

/-- A macro invocation where it is used (PLAN.md, *Source fidelity*): the
macro's name, and the bytes `start` to `stop` of the file `file` (whose
physical file id is `fileId`, as `InternalCpp.Tok.ofile`), from the name
through the closing `)` of its arguments when both are spelled there
(`InternalCpp.ExpRec.ofile`). `record` is its expansion record. -/
structure Invocation where
  «macro» : String
  file : String
  fileId : Nat
  start : Nat
  stop : Nat
  record : Nat
  deriving Inhabited, Repr, BEq

/-- The invocation of the expansion record `r`: for an argument record,
that of the invocation whose argument it is. `none` for a record without
a physical range (an invocation from the text of a predefined or
command-line macro). -/
def TokenOrigins.invocationOf? (o : TokenOrigins) (r : Nat) : Option Invocation := do
  let x ← o.prov.records[r]?
  let (r, x) ← if x.arg && x.inv != 0 then (do pure (x.inv, ← o.prov.records[x.inv]?)) else pure (r, x)
  if x.ofile == 0 then none
  return { «macro» := x.name, file := o.prov.names[x.ofile - 1]?.getD "", fileId := x.ofile,
           start := x.obeg, stop := x.oend, record := r }

/-- The expansion record of the innermost invocation that made a token
(0: none): its expansion record (`TokenOrigins.exp`), or, for a token
computed by a predefined macro (`__LINE__`) or a pragma made by `_Pragma`
outside every macro invocation, the record of that invocation, which the
diagnostics do not see. -/
def TokenOrigins.record (o : TokenOrigins) (t : Syntax.Token) : Nat :=
  if t.pp == 0 then 0 else
  let e := o.prov.exps[t.pp - 1]?.getD 0
  if e != 0 then e else o.direct.get.getD (t.pp - 1) 0

/-- The records of the chain from `e`, as `InternalCpp.chainFrom`. -/
private def chainIdx (exps : Array InternalCpp.ExpRec) : Nat → Nat → Nat → Array Nat → Array Nat
  | 0, _, _, acc => acc
  | fuel + 1, e, stop, acc =>
    if e == 0 || e == stop || acc.size ≥ 256 then acc else
    match exps[e]? with
    | none => acc
    | some r =>
      let acc := if r.arg && r.inner != 0 then chainIdx exps fuel r.inner r.parent acc else acc
      chainIdx exps fuel r.parent stop (acc.push e)

/-- The macro invocations that produced a token, innermost first, each
with its range where it was used: the chain of its expansion record
(`InternalCpp.expansionChain`, the chain that the diagnostics' notes give),
after, for a computed token (`__LINE__`), its computation's
(`InternalCpp.Provenance.direct`). -/
def TokenOrigins.invocations (o : TokenOrigins) (t : Syntax.Token) : Array Invocation :=
  if t.pp == 0 then #[] else
  let e := o.exp t
  let b := o.direct.get.getD (t.pp - 1) 0
  let rs := o.prov.records
  -- A computed token in a replacement list or an argument: its
  -- computation, then the invocations of its expansion record.
  let c := if b != 0 then chainIdx rs 1024 b 0 #[] else #[]
  let c := if e != 0 && !c.contains e then c ++ chainIdx rs 1024 e 0 #[] else c
  c.filterMap o.invocationOf?

/-- The outermost macro invocation that produced a token, if any. -/
def TokenOrigins.outermost? (o : TokenOrigins) (t : Syntax.Token) : Option Invocation :=
  let e := o.record t
  if e == 0 then none else o.invocationOf? (InternalCpp.outermostRec o.prov.records e)

/-- What a piece of a node's source text is (PLAN.md, *Source fidelity*). -/
inductive PieceKind where
  /-- A run of tokens spelled consecutively in the file, outside every macro
  invocation. -/
  | spelled
  /-- An outermost macro invocation, with its record. -/
  | invocation («macro» : String) (record : Nat)
  /-- The tokens of an `#embed` directive (the range of its name). -/
  | embed
  deriving Inhabited, Repr, BEq

/-- A piece of the source text of a node: bytes `start` to `stop` of the
file `file` (physical file id `fileId`), in its reading `inclusion` (a
number of its own for each time a file is read, `#include` by `#include`;
0 for the main file). -/
structure SourcePiece where
  file : String
  fileId : Nat
  start : Nat
  stop : Nat
  kind : PieceKind
  inclusion : Nat := 0
  deriving Inhabited, Repr, BEq

/-- The reading of the physical file `fileId` at the output entry `k`. -/
def TokenOrigins.inclusion (o : TokenOrigins) (fileId k : Nat) : Nat := Id.run do
  let some evs := o.incls.get.get? fileId | return 0
  -- The last change at or before `k`.
  let mut lo := 0
  let mut hi := evs.size
  while lo < hi do
    let mid := (lo + hi) / 2
    if evs[mid]!.1 ≤ k then lo := mid + 1 else hi := mid
  return if lo == 0 then 0 else evs[lo - 1]!.2

/-- The `#embed` directive whose tokens include the output entry `k`
(`InternalCpp.Provenance.embeds`): its physical range. -/
def TokenOrigins.embedAt? (o : TokenOrigins) (k : Nat) : Option (Nat × Nat × Nat) := Id.run do
  let es := o.prov.embeds
  let mut lo := 0
  let mut hi := es.size
  while lo < hi do
    let mid := (lo + hi) / 2
    if es[mid]!.1 ≤ k then lo := mid + 1 else hi := mid
  if lo == 0 then return none
  let (_, k1, f, b, e) := es[lo - 1]!
  return if k < k1 then some (f, b, e) else none

/-- The piece of source text that a token belongs to on its own: its
outermost invocation, or its spelling range. `none` for a token without
provenance, or with a spelling range of a kind that is not in a file. -/
def TokenOrigins.unit? (o : TokenOrigins) (t : Syntax.Token) : Option SourcePiece := do
  if t.pp == 0 then none
  let k := t.pp - 1
  -- The tokens of an `#embed` directive (its `prefix` and `suffix` too):
  -- the directive.
  if let some (f, b, e) := o.embedAt? k then
    return { file := o.prov.names[f - 1]?.getD "", fileId := f, start := b, stop := e,
             kind := .embed, inclusion := o.inclusion f k }
  let e := o.record t
  if e != 0 then
    let i ← o.invocationOf? (InternalCpp.outermostRec o.prov.records e)
    return { file := i.file, fileId := i.fileId, start := i.start, stop := i.stop,
             kind := .invocation i.macro i.record, inclusion := o.inclusion i.fileId k }
  let (f, origin) := InternalCpp.unpackSpell (← o.prov.spellFiles[k]?)
  if f == 0 then none
  let kind ← match origin with
    | .spelled => some PieceKind.spelled
    | .embedded => some .embed
    | _ => none
  return { file := o.prov.names[f - 1]?.getD "", fileId := f, start := ← o.prov.spellBegs[k]?,
           stop := ← o.prov.spellEnds[k]?, kind, inclusion := o.inclusion f k }

/-- Whether the token whose own piece is `u` continues the piece of the
token before it, whose own piece is `prev` (`TokenOrigins.pieces`). -/
def SourcePiece.continues (prev u : SourcePiece) : Bool :=
  prev.fileId == u.fileId && prev.inclusion == u.inclusion &&
  if prev.kind == .spelled && u.kind == .spelled then prev.stop ≤ u.start
  else prev.kind != .spelled && prev.kind == u.kind && prev.start == u.start && prev.stop == u.stop

/-- The source text of the tokens `first` to `last` of `toks` (a node's
tokens, `Syntax.Loc`), as pieces in order (PLAN.md, *Source fidelity*): a
byte range of one file for each maximal run of the tokens spelled
consecutively in that file outside every macro invocation, and the range
of each outermost macro invocation among them (and of each `#embed`).
`none` when a token has no provenance (it is lexed differently from the
preprocessor's token). -/
def TokenOrigins.pieces (o : TokenOrigins) (toks : Array Syntax.Token) (first last : Nat) :
    Option (Array SourcePiece) := do
  let mut out := #[]
  let mut cur : Option SourcePiece := none
  for i in [first:last + 1] do
    let t ← toks[i]?
    if t.kind == .eof then continue
    let u ← o.unit? t
    match cur with
    | none => cur := some u
    | some c =>
      if c.continues u then
        if c.kind == .spelled then cur := some { c with stop := u.stop }
      else
        out := out.push c
        cur := some u
  if let some c := cur then out := out.push c
  return out

/-- Whether a directive of the physical file `fileId` starts at or after
`start` and before `stop`. -/
def TokenOrigins.hasDirective (o : TokenOrigins) (fileId start stop : Nat) : Bool := Id.run do
  let some offs := o.dirs.get.get? fileId | return false
  -- The first directive at or after `start`.
  let mut lo := 0
  let mut hi := offs.size
  while lo < hi do
    let mid := (lo + hi) / 2
    if offs[mid]! < start then lo := mid + 1 else hi := mid
  return lo < offs.size && offs[lo]! < stop

/-- The source text of a node when it is *exact* (PLAN.md, *Source
fidelity*): one range of one file, the tokens spelled consecutively there
outside every macro invocation, with no directive inside it. -/
def TokenOrigins.exact? (o : TokenOrigins) (toks : Array Syntax.Token) (first last : Nat) :
    Option SourcePiece := do
  let ps ← o.pieces toks first last
  let p ← if ps.size == 1 then ps[0]? else none
  if p.kind != .spelled || o.hasDirective p.fileId p.start p.stop then none
  return p

/-- The source pieces of the token stream `toks`, indexed once so that the
pieces of any interval of it, `SourceIndex.pieces`, cost the number of
pieces (times a logarithm), not the number of tokens. It gives what
`TokenOrigins.pieces` gives: a piece ends where a token does not continue
the previous token's (`SourcePiece.continues`). -/
structure SourceIndex where
  origins : TokenOrigins
  toks : Array Syntax.Token
  /-- Each token's own piece (`TokenOrigins.unit?`; none for the end of
  file). -/
  units : Array (Option SourcePiece)
  /-- The tokens that start a piece (do not continue the previous token's),
  in order. -/
  breaks : Array Nat
  /-- For each `i`, the number of tokens before it that have no piece of
  their own, the end of file apart. -/
  missing : Array Nat

/-- Index the pieces of `toks`. -/
def TokenOrigins.index (o : TokenOrigins) (toks : Array Syntax.Token) : SourceIndex := Id.run do
  let units := toks.map fun t => if t.kind == .eof then none else o.unit? t
  let mut breaks := #[]
  let mut missing := Array.mkEmpty (toks.size + 1)
  let mut nm := 0
  let mut prev : Option SourcePiece := none
  for i in [0:toks.size] do
    missing := missing.push nm
    if toks[i]!.kind == .eof then continue
    match units[i]! with
    | none => nm := nm + 1; prev := none; breaks := breaks.push i
    | some u =>
      if !(prev.any (·.continues u)) then breaks := breaks.push i
      prev := some u
  missing := missing.push nm
  return { origins := o, toks, units, breaks, missing }

/-- The index of the first element of the sorted array `a` that is greater
than `x`. -/
private def firstAbove (a : Array Nat) (x : Nat) : Nat := Id.run do
  let mut lo := 0
  let mut hi := a.size
  while lo < hi do
    let mid := (lo + hi) / 2
    if a[mid]! ≤ x then lo := mid + 1 else hi := mid
  return lo

/-- The pieces of the tokens `first` to `last` (`TokenOrigins.pieces`). -/
def SourceIndex.pieces (x : SourceIndex) (first last : Nat) : Option (Array SourcePiece) := do
  if last < first || last + 1 ≥ x.missing.size then none
  if x.missing[last + 1]! != x.missing[first]! then none
  -- The tokens other than the end of file.
  let real (i : Nat) : Bool := (x.toks[i]?.map (·.kind != .eof)).getD false
  let piece (a b : Nat) : Option SourcePiece := do
    let b := if real b || b == a then b else b - 1
    let ua ← x.units[a]?.join
    let ub ← x.units[b]?.join
    return if ua.kind == .spelled then { ua with stop := ub.stop } else ua
  let mut out := #[]
  let mut a := first
  if !real a then
    if a == last then return #[]
    a := a + 1
  let mut k := firstAbove x.breaks a
  while h : k < x.breaks.size do
    let b := x.breaks[k]
    if b > last then break
    out := out.push (← piece a (b - 1))
    a := b
    k := k + 1
  out := out.push (← piece a last)
  return out

/-- The node's text when it is exact (`TokenOrigins.exact?`). -/
def SourceIndex.exact? (x : SourceIndex) (first last : Nat) : Option SourcePiece := do
  let ps ← x.pieces first last
  let p ← if ps.size == 1 then ps[0]? else none
  if p.kind != .spelled || x.origins.hasDirective p.fileId p.start p.stop then none
  return p

/-- Give each diagnostic located at a token produced by macro replacement
the notes "in expansion of macro M" of that token's expansion chain, and
that chain as its `expansion`. -/
def TokenOrigins.annotate (o? : Option TokenOrigins) (ds : Array Diagnostic) : Array Diagnostic :=
  match o? with
  | none => ds
  | some o => ds.map fun d =>
    match d.range with
    | some r =>
      match o.byPos.get.get? (r.start.file, r.start.offset) with
      | some k => { d with notes := d.notes ++ o.prov.notes k, expansion := d.expansion ++ o.prov.expansions k }
      | none => d
    | none => d

/-- The diagnostic for a lexer error. A `_BitInt` constant
(`unsupported.bitint`) is `profile.bitint` when the profile rejects
`_BitInt`, as the elaborator reports the type, and an imaginary constant
that the lexer refuses (`unsupported.complex`: an integer or `long double`
one) is `profile.complex` when the profile rejects complex types. -/
def lexDiagnostic (opts : Options) (ld : Syntax.LexDiag) : Diagnostic :=
  let asProfile (f : ProfileFeature) :=
    Diagnostic.error f.diagId (Profile.message f) (some ⟨ld.pos, ld.pos⟩)
  if ld.id == "unsupported.bitint" && opts.profile.rejects .bitInt then asProfile .bitInt
  else if ld.id == "unsupported.complex" && opts.profile.rejects .complex then asProfile .complex
  else Diagnostic.error ld.id ld.message (some ⟨ld.pos, ld.pos⟩)

/-- `Syntax.parseTextFull` with the provenance of the text, when the
built-in preprocessor wrote it (`InternalCpp.Result.provenance`, recorded
with `Config.track`): lex and parse the preprocessed text `text`, whose
first presumed file is `file`, and return the tree, the lexer's and
parser's diagnostics and the files that line markers flagged as system
headers. With the provenance, as the frontend's own run does
(`lexPreprocessed`), each token and so each diagnostic has its exact
column, that of its spelling in the file (across line splices and
trigraphs, which the text no longer has) or of the outermost macro name for
a token produced by macro replacement, rather than its column in the text,
and a diagnostic there has the notes and expansion chain of the macros
(`TokenOrigins.annotate`). Without it, this is `Syntax.parseTextFull`
(`parseTextFullWithProvenance_none`). -/
def Syntax.parseTextFullWithProvenance (d : Dialect) (file text : String)
    (prov? : Option InternalCpp.Provenance) (x86 : Bool := false) :
    Syntax.TranslationUnit × Array Diagnostic × Std.HashSet String :=
  match prov? with
  | none => Syntax.parseTextFull d file text x86
  | some _ =>
    let (toks, lexDiags, origins) := lexPreprocessed d file text prov?
    let ds := lexDiags.map fun ld => Diagnostic.error ld.id ld.message (some ⟨ld.pos, ld.pos⟩)
    let sys := Syntax.systemFiles toks
    let (tu, pds) := Syntax.parse d toks x86
    (tu, TokenOrigins.annotate origins (ds ++ pds), sys)

/-- Without a provenance, `Syntax.parseTextFullWithProvenance` is
`Syntax.parseTextFull`. -/
theorem parseTextFullWithProvenance_none (d : Dialect) (file text : String) (x86 : Bool) :
    Syntax.parseTextFullWithProvenance d file text none x86 = Syntax.parseTextFull d file text x86 := rfl

/-- Run the preprocessor, lexer and parser on a file, with the external
preprocessor environment already probed and checked
(`ExternalCpp.probeChecked`). `-` is the standard input. -/
def parseFile (env : ExternalCpp.CheckedEnv) (opts : Options) (file : String) :
    IO FrontendResult := do
  let r ← parseFileWithOrigins env opts file
  return r.1
where
  parseFileWithOrigins (env : ExternalCpp.CheckedEnv) (opts : Options) (file : String) :
      IO (FrontendResult × Option TokenOrigins) := do
    let (diags, r?) ← preprocessFull env opts file
    let some (text, prov?) := r? | return ({ diagnostics := diags, tu := none }, none)
    let (toks, lexDiags, origins) := lexPreprocessed opts.dialect (displayName file) text prov?
    let ds := lexDiags.map (lexDiagnostic opts)
    let sys := Syntax.systemFiles toks
    let (tu, pds, toks) := Syntax.parseFull opts.dialect toks (opts.target.arch == "x86_64")
    return ({ diagnostics := diags ++ TokenOrigins.annotate origins (ds ++ pds), tu := some tu,
              systemFiles := sys, tokens := toks, origins }, origins)

/-- Preprocess, parse and type a file (`Elab.typeTranslationUnit`): the
typed source tree, whose declarations get their provenance and
scopes as typing declares them (`declSource`), and the diagnostics. Typing runs only when
parsing produced no errors. `elaborateFile` is this, then `finishFile`. -/
def typeFile (env : ExternalCpp.CheckedEnv) (opts : Options) (file : String) :
    IO (Array Diagnostic × Option TypedSource.Program) := do
  let (r, origins) ← parseFile.parseFileWithOrigins env opts file
  -- After parsing, typing needs the tokens only for the declarations'
  -- provenance and scopes (`declSource`).
  let diags := r.diagnostics
  let sys := r.systemFiles
  let some tu := r.tu | return (diags, none)
  if diags.any (·.severity == .error) then return (diags, none)
  let (t, ds) := Elab.typeTranslationUnit opts sys tu (declSource r.tokens origins)
  return (diags ++ TokenOrigins.annotate origins ds, some t)

/-- Lowering, after `typeFile` (`Elab.lowerOrReport`): the program, or for
a `LowerError` (a frontend bug) an empty program and, when there is no
error yet, the internal diagnostic `internal.lower`. -/
def finishFile : Array Diagnostic × Option TypedSource.Program → Array Diagnostic × Option Ast.Program
  | (ds, none) => (ds, none)
  | (ds, some t) => let (p, ds) := Elab.lowerOrReport t ds; (ds, some p)

/-- Preprocess, parse and elaborate a file: `typeFile`, then `finishFile`.
Elaboration runs only when parsing produced no errors. The declarations get
their provenance. The checker is not run. -/
def elaborateFile (env : ExternalCpp.CheckedEnv) (opts : Options) (file : String) :
    IO (Array Diagnostic × Option Ast.Program) :=
  finishFile <$> typeFile env opts file

/-- `elaborateFile` is `finishFile` of `typeFile` on the same run. -/
theorem elaborateFile_eq (env : ExternalCpp.CheckedEnv) (opts : Options) (file : String) :
    elaborateFile env opts file = finishFile <$> typeFile env opts file := rfl

/-- **The file's program lowers its typed source tree**: a program that
`finishFile` gives is `lower` of the tree, with typing's diagnostics,
unless lowering failed (`internal.lower`, a frontend bug). -/
theorem finishFile_lower {ds ds' : Array Diagnostic} {t : TypedSource.Program} {p : Ast.Program}
    (h : finishFile (ds, some t) = (ds', some p)) :
    (TypedSource.lower t = .ok p ∧ ds' = ds) ∨ ∃ e, TypedSource.lower t = .error e := by
  simp only [finishFile, Elab.lowerOrReport] at h
  split at h
  · rename_i q hq
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    exact .inl ⟨by rw [hq, h.2], h.1.symm⟩
  · rename_i e he
    exact .inr ⟨e, he⟩

end LeanCFrontend
