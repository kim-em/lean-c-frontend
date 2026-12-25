/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Preprocess.Internal.State

/-!
# Translation phase 4

Macro replacement, directives and the reading of source files.

## Rescanning

Macro replacement follows C11 6.10.3.4 with a stack of contexts. Replacing
a macro pushes its replacement list (after argument substitution, `#` and
`##`) as a context; tokens are read from the innermost context, and from the
file when there is none. While a macro's context is on the stack, an
identifier naming it that is read is painted blue and never replaced again.
A context is removed when it has been read completely, so a function-like
macro name at the end of a replacement can take its arguments from the
following tokens (C11 6.10.3.4p1). In `f(2)(9)` with `#define f(a) a*g`
and `#define g(a) f(a)` this gives `2*9*g`, one of the two results that
C11 6.10.3.4p4 allows, and the one GCC and Clang give.

An argument is macro-replaced on its own (C11 6.10.3.1p1): its tokens are
pushed as a barrier context, which reading cannot go past, so an invocation
in it must be complete in it. The macros whose contexts are on the stack
stay disabled while it is replaced.

## White space

A token records whether white space precedes it; `#` (C11 6.10.3.2p2) and
the output need it. The first token of a replacement takes the white space
of the macro name (and the first token of a substituted argument that of the
parameter); when a replacement or a substituted argument is empty, its white
space passes to the next token. These are GCC's rules; the standard leaves
the white space between the tokens of a replacement unspecified.

## Locations

Every token keeps its spelling location (presumed file, line and byte
column), and its expansion record: the macro and the location of the name
that invoked it, and the record of that name in turn, so that diagnostics
can say "in expansion of macro M" with exact columns. A token produced by a
replacement (including the tokens of its arguments) is written at the
position of the outermost macro name, as the host preprocessors write
them.
-/

namespace LeanCFrontend.InternalCpp

open Std

variable {ω : Type}

/-! ## Basic operations -/

/-- The id of the presumed file name `name`, known by the key `key`. -/
def internNameAs (key name : String) : PPM ω Nat := do
  match (← get).nameIds.get? key with
  | some i => return i
  | none =>
    modifyGet fun st => (st.names.size,
      { st with cold.names := st.names.push name, cold.nameIds := st.nameIds.insert key st.names.size })

def internName (s : String) : PPM ω Nat := internNameAs s s

def nameOf (i : Nat) : PPM ω String := return (← get).names[i]?.getD ""

/-- The records from `e` on, innermost first, up to `stop`. An argument
record is preceded by the expansions that produced the token before it
became the argument (`ExpRec.inner`, up to the invocation's own record), so
that `A` is in the chain of `B` in `ID(A)` with `#define A B`. `fuel`
bounds the walk. -/
def chainFrom (exps : Array ExpRec) : Nat → Nat → Nat → Array ExpRec → Array ExpRec
  | 0, _, _, acc => acc
  | fuel + 1, e, stop, acc =>
    if e == 0 || e == stop || acc.size ≥ 256 then acc else
    match exps[e]? with
    | none => acc
    | some r =>
      let acc := if r.arg && r.inner != 0 then chainFrom exps fuel r.inner r.parent acc else acc
      chainFrom exps fuel r.parent stop (acc.push r)

/-- The expansion records of a token, innermost first. -/
def expansionChain (exps : Array ExpRec) (e : Nat) : Array ExpRec := chainFrom exps 1024 e 0 #[]

/-- The notes "in expansion of macro M" for the expansion record `exp`. -/
def notesOf (exps : Array ExpRec) (names : Array String) (exp : Nat) : List DiagNote :=
  (expansionChain exps exp).toList.take 64 |>.map fun r =>
    let p : SrcPos := { file := names[r.file]?.getD "", line := r.line, col := r.col }
    let what := if r.arg then "in an argument of macro" else "in expansion of macro"
    { range := some ⟨p, p⟩, message := s!"{what} '{r.name}'" }

/-- The macro expansions of the expansion record `exp`, innermost first
(`Diagnostic.expansion`): the same chain as `notesOf`. -/
def expansionsOf (exps : Array ExpRec) (names : Array String) (exp : Nat) : List MacroExpansion :=
  (expansionChain exps exp).toList.take 64 |>.map fun r =>
    let p : SrcPos := { file := names[r.file]?.getD "", line := r.line, col := r.col }
    { «macro» := r.name, range := some ⟨p, p⟩ }

/-- The notes "in expansion of macro M" for a token's expansion records. -/
def expansionNotes (st : St ω) (exp : Nat) : List DiagNote := notesOf st.exps st.names exp

/-- The location of a token, as a source range covering its spelling. -/
def tokRange (st : St ω) (t : Tok) : SrcRange :=
  let p : SrcPos := { file := st.names[t.sfile]?.getD "", line := t.sline, col := t.col }
  let len := t.text.length
  ⟨p, { p with col := t.col + (if len > 0 then len - 1 else 0) }⟩

/-- Report a diagnostic at a token. Warnings in system headers are not
reported, as in GCC. -/
def report (sev : Severity) (id msg : String) (t? : Option Tok) (force := false) : PPM ω Unit := do
  if sev == .warning && !force && (t?.map (·.sys)).getD false then return
  modify fun st =>
    let range := t?.map (tokRange st)
    let notes := match t? with
      | some t => expansionNotes st t.exp
      | none => []
    let expansion := match t? with
      | some t => expansionsOf st.exps st.names t.exp
      | none => []
    { st with cold.diags := st.diags.push { id, severity := sev, range, message := msg, notes, expansion },
              cold.errors := st.errors + (if sev == .error then 1 else 0) }

def err (id msg : String) (t? : Option Tok) : PPM ω Unit := report .error id msg t?
def warn (id msg : String) (t? : Option Tok) : PPM ω Unit := report .warning id msg t?

/-- Stop preprocessing with a fatal error. -/
def fatal (id msg : String) (t? : Option Tok) : PPM ω α := do
  err id msg t?
  modify fun st => { st with stopped := true }
  throw (IO.userError abortMessage)

/-- Report `Str.nonUtf8Id` for the token `t`, whose bytes are not UTF-8,
at the line `line` of the presumed file `file` (an output line, for a
token that reaches the output): once per line, and at most
`Str.nonUtf8Limit` times. The column is that of the byte for a token
spelled in the source, `col` otherwise. With `bytes?`, the bytes are those
that the token denotes (a `#line` file name with its escapes interpreted),
and the column of a spelled token is its own. -/
def reportNonUtf8 (t : Tok) (file line col : Nat) (bytes? : Option ByteArray := none) :
    PPM ω Unit := do
  let st ← get
  -- The count and the last line come from the diagnostics (they are rare,
  -- and the state has no fields for them, which every token would copy).
  let mine := st.diags.filter (·.id == Str.nonUtf8Id)
  let fname := st.names[file]?.getD ""
  if mine.size ≥ Str.nonUtf8Limit then return
  if let some d := mine.back? then
    if let some r := d.range then
      if r.start.file == fname && r.start.line == line then return
  let bs := bytes?.getD (Str.decodeNonUtf8 t.text)
  let off := (Str.firstNonUtf8 bs 0 bs.size).getD 0
  -- Bytes made by escapes (`bytes?`, a `#line` file name) are not the
  -- token's spelling: the column is the token's.
  let col := if t.exp == 0 && t.origin == .spelled then t.col + (if bytes?.isSome then 0 else off)
    else col
  let p : SrcPos := { file := fname, line, col }
  let n := mine.size + 1
  let notes := expansionNotes st t.exp ++
    (if n == Str.nonUtf8Limit then [({ message := Str.nonUtf8LimitNote } : DiagNote)] else [])
  let d : Diagnostic :=
    { id := Str.nonUtf8Id, severity := .error, range := some ⟨p, p⟩,
      message := Str.nonUtf8Message bs[off]!, notes,
      expansion := expansionsOf st.exps st.names t.exp }
  set { st with cold.diags := st.diags.push d, cold.errors := st.errors + 1 }

/-- `reportNonUtf8` at the token's own presumed line, for a token that is
evaluated rather than written to the output (`#if`). -/
def refuseNonUtf8 (t : Tok) : PPM ω Unit := reportNonUtf8 t t.pfile t.pline t.pcol

/-- The lexer's diagnostics about an identifier that the preprocessor cannot
name as GCC 14 does: a named universal character name in one
(`unsupported.named-escape`), one not valid in an identifier
(`lex.bad-ucn`, also in a pp-number) and a combining mark first
(`lex.bad-ident-start`). They are errors wherever the text is lexed: a
skipped group's directive, `_Pragma`'s operand and `-D` too. -/
def refusedIdent (id : String) : Bool :=
  id == "unsupported.named-escape" || id == "lex.bad-ucn" || id == "lex.bad-ident-start"

def lexCfgOf (cfg : Config) (f : FileState) : LexCfg :=
  { trigraphs := cfg.trigraphs, c23 := cfg.c23, unicodePrefixes := cfg.dialect.hasUnicodeLiterals, gnu := cfg.dialect.gnu, sfile := f.fid, lineDelta := f.delta, sys := f.sys, ofile := f.ofid + 1,
    site := 2 * (f.source + 1) + (if f.sys then 1 else 0) }

/-- Count tokens produced by replacement against the limit. -/
def addWork (n : Nat) (at_ : Tok) : PPM ω Unit := do
  let st ← get
  let w := st.work + n
  -- Replacement is done in memory before its tokens are written, so the
  -- output limit also bounds it: more than 8 tokens of replacement work per
  -- byte of allowed output stops with `cpp.output-limit` (with the default
  -- limits the expansion limit is the lower one).
  let outCap := 8 * st.cfg.limits.maxOutputBytes
  if w > outCap && outCap < st.cfg.limits.maxExpansionTokens then
    fatal "cpp.output-limit"
      s!"macro expansion would exceed the limit of {st.cfg.limits.maxOutputBytes} bytes of \
        preprocessed text (more than {outCap} tokens of replacement)" (some at_)
  if w > st.cfg.limits.maxExpansionTokens then
    fatal "cpp.expansion-limit"
      s!"macro expansion produced more than {st.cfg.limits.maxExpansionTokens} tokens" (some at_)
  set { st with work := w }

/-- With `on` (`Config.track`, outside the replacement of an argument,
`St.argPrescan`): an outermost invocation of a macro, whose name is the
token `n` (spelled in the file, `n.exp` is 0), starts. It is the invocation
whose end the output tokens it produces get (`Ends.stop`), so far none
(#634). Not inlined, as `pushWhen`. -/
@[noinline] def startOuter (on : Bool) (n : Tok) (tr : Track) : Track :=
  if !on then tr
  else { tr with ends := { tr.ends with file := n.pfile, line := n.pline, col := n.pcol, stop := 0 } }

/-- With `on` (`Config.track`, outside the replacement of an argument): an
invocation whose name is the token `n` ends at the closing `)` `c`,
spelled in the file (`c.exp` is 0). If `n` is the outermost invocation's
name or produced by it (it is at that name's place, `Tok.pcol`), the
outermost invocation ends there, if it is in the presumed file of its
name (`Ends.stop`, #634): the closing parentheses read from the file
are read in the order they are written there, so the last is the latest
(whatever the presumed lines, which `#line` may move back). Not inlined,
as `pushWhen`. -/
@[noinline] def noteEnd (on : Bool) (n c : Tok) (tr : Track) : Track :=
  if !on || c.pcol ≥ 16777216 then tr else
  let es := tr.ends
  let e := c.pline * 16777216 + c.pcol
  if n.pfile != es.file || n.pline != es.line || n.pcol != es.col || c.pfile != n.pfile then tr
  else { tr with ends := { es with stop := e } }

/-- A new expansion record: an invocation of `name` at the name token `n`,
whose arguments end at `close?`; or, with `arg`, the passage of tokens
whose record was `inner` through an argument of the invocation whose
record is `inv`. With `Config.track` the record has the invocation's
physical range (`ExpRec.ofile`): from the name through the closing `)` when
both are spelled where the invocation is (in the file, or in the same
replacement list), otherwise the name's range. -/
def newExp (name : String) (n : Tok) (arg := false) (inner := 0) (close? : Option Tok := none)
    (inv := 0) : PPM ω Nat :=
  modifyGet fun st =>
    let r : ExpRec := { name, file := n.sfile, line := n.sline, col := n.col, parent := n.exp, arg, inner }
    let exps := st.exps
    let r := if !st.cfg.track then r
      else if arg then
        { r with inv, argOnly := inner == 0 || (exps[inner]?.map (·.argOnly)).getD false }
      else
        let oend := match close? with
          | some c => if c.ofile == n.ofile && c.exp == n.exp && n.oend ≤ c.oend then c.oend else n.oend
          | none => n.oend
        { r with ofile := n.ofile, obeg := n.obeg, oend }
    let k := exps.size
    let root := if n.exp == 0 then (if arg && r.inv != 0 then r.inv else k)
      else (exps[n.exp]?.map (·.root)).getD n.exp
    let r := if st.cfg.track then { r with root } else r
    let st := { st with exps := #[] }
    -- An outermost invocation outside the replacement of an argument
    -- starts (`startOuter`).
    (k, { st with exps := exps.push r,
                  tr := startOuter (st.cfg.track && !arg && n.exp == 0 && st.argPrescan == 0) n st.tr })

/-- The record of the outermost invocation in the chain of the record `e`
(not 0): its last ancestor, or, when that is an argument record, the
record of the invocation whose argument it is. -/
def outermostRec (exps : Array ExpRec) (e : Nat) : Nat :=
  match exps[e]? with
  | some r => if r.root != 0 then r.root else e
  | none => e

/-- The physical range that a token occupies where it is used outside every
macro invocation: its spelling range, or for a token produced by macro
replacement, the range of its outermost invocation. -/
def outerRange (exps : Array ExpRec) (t : Tok) : Nat × Nat × Nat :=
  if t.exp == 0 then (t.ofile, t.obeg, t.oend) else
  match exps[outermostRec exps t.exp]? with
  | some r => (r.ofile, r.obeg, r.oend)
  | none => (0, 0, 0)

/-- With `Config.track`: the invocation whose name is `n` ends at `c`. When
the name came from a replacement list, and `c` is after the end of the
outermost invocation's range (`#define F G` and `F(1)`, with `G`
function-like), that range is extended to cover it. -/
def extendOuter (n c : Tok) : PPM ω Unit := modify fun st =>
  if !st.cfg.track || n.exp == 0 then st else
  let top := outermostRec st.exps n.exp
  match st.exps[top]? with
  | none => st
  | some r =>
    let (f, b, e) := outerRange st.exps c
    if f != 0 && f == r.ofile && r.obeg ≤ b && r.oend < e then
      let exps := st.exps
      let st := { st with exps := #[] }
      { st with exps := exps.set! top { r with oend := e } }
    else st

/-- `es` with the output entry `k` at the place `v` (`pushEnd`; 0: none). -/
@[noinline] def pushEndAt (es : Ends) (k v : Nat) : Ends :=
  let rs := es.runs
  let n := rs.size
  -- The place of the run the last token is in (0: none).
  let open_ := if n ≥ 3 then rs[n - 2]! * 16777216 + rs[n - 1]! else 0
  if v == open_ then es
  else { es with runs := ((rs.push k).push (v / 16777216)).push (v % 16777216) }

/-- `es` with the output token `k`, `t`: where the current outermost
invocation ends (`Ends.stop`), for a token from a macro at its name's
place, else none. A run starts only where the place changes
(`Ends.runs`), so that most tokens leave `es` as it is. -/
@[noinline] def pushEnd (es : Ends) (k : Nat) (t : Tok) : Ends :=
  let v := if t.exp != 0 && t.pcol == es.col && t.pline == es.line && t.pfile == es.file
    then es.stop else 0
  pushEndAt es k v

/-- With `Config.history`: the macro `name` is now `m?` (`St.macroLog`). -/
def logMacro (name : String) (m? : Option Macro) : PPM ω Unit := modify fun st =>
  if !st.cfg.history then st
  else
    -- While looking for `(` after a name (`lookParen`), the name is
    -- written after the change, but its expansion was decided before it.
    let k := st.trackOuts.size + (if st.lookahead > 0 then 1 else 0)
    { st with tr.macroLog := st.macroLog.push (k, name, m?) }

def modifyFile (g : FileState → FileState) : PPM ω Unit :=
  modify fun st => { st with files := st.files.modify (st.files.size - 1) g }

def isDefined (name : String) : PPM ω Bool := return (← get).macros.contains name

/-- Whether a macro's context is on the stack. -/
@[inline] def disabled (st : St ω) (name : String) : Bool := st.active.getD name 0 > 0

/-- One context of `name` fewer on the stack. -/
@[inline] def deactivate (active : HashMap String Nat) (name : String) : HashMap String Nat :=
  if name.isEmpty then active else
  match active.get? name with
  | some k => if k ≤ 1 then active.erase name else active.insert name (k - 1)
  | none => active

/-- Stop when the output has grown beyond its limit. Called after every
write to the output (tokens, directive lines and line markers), and the
final line break is checked by `runWith`. -/
def checkOutput (at_ : Option Tok) : PPM ω Unit := do
  let st ← get
  if st.w.buf.utf8ByteSize > st.cfg.limits.maxOutputBytes then
    fatal "cpp.output-limit"
      s!"the preprocessed text exceeds {st.cfg.limits.maxOutputBytes} bytes" at_

/-- Write a directive line. With `src?` (a `#pragma` line) and
`Config.track`, the line is an output entry of the provenance, which the
lexer joins to its pragma token: its expansion record is `at_`'s, and its
spelling range `src?`'s (the directive, or the `_Pragma` invocation), with
`src?`'s `Tok.brec`. -/
def writeLine (text : String) (at_ : Tok) (src? : Option Tok := none) : PPM ω Unit := do
  modify fun st =>
    let w := st.w.directiveLine st.names text at_.pfile at_.pline at_.sys
    let st := { st with w }
    match src? with
    | some src =>
      if !st.cfg.track then st else
      let len := text.utf8ByteSize
      let k := st.trackOuts.size
      let direct := if src.brec != 0 then st.trackDirect.push (k, src.brec) else st.trackDirect
      -- A `#pragma` line between the arguments of an invocation: inside
      -- its range (`argLines`).
      let argLines := if st.inArgs > 0 && st.lookahead == 0 then st.argLines.push k else st.argLines
      let st := { st with tr.trackDirect := #[], tr.argLines := #[] }
      -- The line, and its line break, end the text.
      { st with tr.trackCols := st.trackCols.push 0, tr.trackExps := st.trackExps.push at_.exp,
                tr.trackSpellFiles := st.trackSpellFiles.push (packSpell src.ofile src.origin),
                tr.trackSpellBegs := st.trackSpellBegs.push src.obeg,
                tr.trackSpellEnds := st.trackSpellEnds.push src.oend,
                tr.trackOuts := st.trackOuts.push (packOut (w.buf.utf8ByteSize - len - 1) len),
                tr.trackSites := st.trackSites.push at_.site, tr.trackDirect := direct, tr.argLines := argLines,
                -- No invocation's end (`Provenance.ends`): the line is
                -- where it is.
                tr.ends := pushEndAt st.tr.ends k 0 }
    | none => st
  checkOutput (some at_)

/-- Write a directive line (`#pragma`, `#ident`; see `writeLine`). While
looking ahead for the `(` of a macro invocation it is kept until the token
before it has been written. -/
def emitLine (text : String) (at_ : Tok) (src? : Option Tok := none) : PPM ω Unit := do
  if (← get).lookahead > 0 then
    modify fun st => { st with cold.deferred := st.deferred.push (text, at_, src?) }
  else writeLine text at_ src?

/-- Write the directive lines kept by `emitLine`. -/
def flushDeferred : PPM ω Unit := do
  let ds := (← get).deferred
  if ds.isEmpty then return
  modify fun st => { st with cold.deferred := #[] }
  for (text, at_, src?) in ds do writeLine text at_ src?

/-- `xs`, with `x` pushed when `b`. Not inlined, as the helpers below: a
branch between reading the state and rebuilding it would keep the compiler
from rebuilding it in place, and the state has many fields. -/
@[noinline] def pushWhen (b : Bool) (xs : Array α) (x : α) : Array α :=
  if b then xs.push x else xs

/-- `ds` (`St.trackDirect`) with the output entry `k`, made by the
builtin expansion `brec`, unless `brec` is 0 (none); the pair is built only
then. -/
@[noinline] def pushDirect (ds : Array (Nat × Nat)) (k brec : Nat) : Array (Nat × Nat) :=
  if brec != 0 then ds.push (k, brec) else ds

/-- The regions of `#embed` directives (`St.trackEmbeds`), with the output
entry `k` of the directive `embedAt`, if any. -/
@[noinline] def pushEmbed (es : Array (Nat × Nat × Nat × Nat × Nat)) (embedAt : Option (Nat × Nat × Nat))
    (k : Nat) : Array (Nat × Nat × Nat × Nat × Nat) :=
  match embedAt with
  | none => es
  | some (f, b, e) =>
    match es.back? with
    | some (k0, k1, f', b', e') =>
      if k1 == k && f' == f && b' == b && e' == e then es.set! (es.size - 1) (k0, k + 1, f, b, e)
      else es.push (k, k + 1, f, b, e)
    | none => es.push (k, k + 1, f, b, e)

/-- `packOut`, not inlined (see `pushWhen`). -/
@[noinline] def packOut' (offset len : Nat) : Nat := packOut offset len

/-- The token `t`, produced by macro replacement, is a pp-number or another
character spelled in the arguments of the invocations of its chain, in the
presumed file of the outermost one, at another place than that
invocation's name: every record of its chain is an argument record
(`ExpRec.argOnly`) down to a token read from the file (a token pasted to it
keeps its spelling place, `paste`). GCC 14 reports a diagnostic about it
there (`Provenance.written`, #642). Not inlined (see `pushWhen`). -/
@[noinline] def writtenInArgs (exps : Array ExpRec) (t : Tok) : Bool :=
  t.exp != 0 && (t.kind == .number || t.kind == .other) && t.sfile == t.pfile &&
    !(t.sline == t.pline && t.col == t.pcol) && (exps[t.exp]?.map (·.argOnly)).getD false

/-- With `track` (`Config.track`), `tr` with the provenance of the output
token `t`, which ends at `stop` in the text, on its presumed line (the
writer writes every token there, `Writer.token`, #642); `embedAt` is
`St.embedAt`; with `written`, `t` is `writtenInArgs`. -/
@[noinline] def trackEmit (track : Bool) (t : Tok) (stop : Nat)
    (embedAt : Option (Nat × Nat × Nat)) (written : Bool) (tr : Track) : Track :=
  if !track then tr else
  let len := t.text.utf8ByteSize
  let k := tr.trackOuts.size
  -- A pp-number or other character spelled in an argument
  -- (`Provenance.written`).
  -- (A `#line 0` gives line 0, which a diagnostic shows as line 1, as the
  -- lexer does.)
  let tr := if written then { tr with trackWritten := tr.trackWritten.push (k, max t.sline 1, t.col) } else tr
  -- Where the outermost invocation of a token from a macro ends, as far
  -- as it is read now (`Provenance.ends`, `pushEnd`).
  { tr with trackCols := tr.trackCols.push t.pcol, trackExps := tr.trackExps.push t.exp,
            ends := pushEnd tr.ends k t,
            trackSpellFiles := tr.trackSpellFiles.push (packSpell t.ofile t.origin),
            trackSpellBegs := tr.trackSpellBegs.push t.obeg,
            trackSpellEnds := tr.trackSpellEnds.push t.oend,
            trackOuts := tr.trackOuts.push (packOut' (stop - len) len),
            trackSites := tr.trackSites.push t.site,
            trackDirect := pushDirect tr.trackDirect k t.brec,
            trackEmbeds := pushEmbed tr.trackEmbeds embedAt k }

/-- Write a token to the output. -/
def emit (t : Tok) : PPM ω Unit := do
  modify fun st =>
    let w := st.w.token st.names t
    { st with w, outToks := pushWhen st.cfg.collect st.outToks t,
              tr := trackEmit st.cfg.track t w.buf.utf8ByteSize st.embedAt
                (st.cfg.track && t.exp != 0 && writtenInArgs st.exps t) st.tr }
  -- At the output line the token was written on, as the external
  -- preprocessor's output is checked.
  if t.nonUtf8 then
    let w := (← get).w
    reportNonUtf8 t w.curFile w.curLine t.pcol
  checkOutput (some t)
  flushDeferred

/-- Spell tokens back as text: one space where white space was. -/
def spell (ts : Array Tok) : String := Id.run do
  let mut s := ""
  let mut first := true
  for t in ts do
    if t.kind == .placemarker then continue
    if !first && t.ws then s := s.push ' '
    -- In a message, bytes that are not UTF-8 are shown as U+FFFD.
    s := s ++ (if t.nonUtf8 then String.fromUTF8Lossy (Str.decodeNonUtf8 t.text) else t.text)
    first := false
  return s

/-- Spell the tokens of a pragma as GCC writes them: a space where white
space was, or where the tokens would otherwise run together. -/
def spellPragma (ts : Array Tok) : String := Id.run do
  let mut s := ""
  let mut prev : Option Tok := none
  for t in ts do
    if t.kind == .placemarker then continue
    match prev with
    | some p => if t.ws || pasteHazard p.kind p.text t.kind t.text then s := s.push ' '
    | none => pure ()
    s := s ++ t.text
    prev := some t
  return s

/-- `#` applied to tokens (C11 6.10.3.2p2). -/
def stringify (ts : Array Tok) : String × Bool := Id.run do
  let mut s := "\""
  let mut first := true
  for t in ts do
    if t.kind == .placemarker then continue
    if !first && t.ws then s := s.push ' '
    first := false
    if t.kind == .string || t.kind == .char then
      for c in t.text.toList do
        if c == '"' || c == '\\' then s := s.push '\\'
        s := s.push c
    else s := s ++ t.text
  -- A final unescaped backslash would make the literal invalid; GCC drops
  -- it with a warning.
  let body := (s.drop 1).toString
  let trailing := (body.toList.reverse.takeWhile (· == '\\')).length
  if trailing % 2 == 1 then
    return ((s.dropEnd 1).toString ++ "\"", true)
  return (s ++ "\"", false)

/-- The contents of a string literal token, without prefix and quotes. -/
def stringContents (t : Tok) : String :=
  let s := t.text
  let i := (s.toList.findIdx? (· == '"')).getD 0
  let body := s.toList.drop (i + 1)
  String.ofList (body.take (body.length - 1))

/-- Undo `\\` and `\"` (C11 6.10.9p1). -/
def destringise (s : String) : String := Id.run do
  let mut o := ""
  let mut esc := false
  for c in s.toList do
    if esc then
      if c != '"' && c != '\\' then o := o.push '\\'
      o := o.push c
      esc := false
    else if c == '\\' then esc := true
    else o := o.push c
  if esc then o := o.push '\\'
  return o

/-- A problem in the escape sequences of a `#line` file name: an error
(`true`) or a warning, its identifier and its message (GCC's). -/
abbrev EscapeProblem := Bool × String × String

/-- The bytes of a code point in UTF-8, extended as GCC extends it to the
values above U+10FFFF that it accepts (up to 0x7FFFFFFF, in five or six
bytes). -/
def extendedUtf8 (v : Nat) : List UInt8 :=
  if v < 0x200000 then Syntax.encodeUtf8 v
  else
    let cont (k : Nat) : UInt8 := (0x80 ||| ((v >>> (6 * k)) &&& 0x3F)).toUInt8
    if v < 0x4000000 then [(0xF8 ||| (v >>> 24)).toUInt8, cont 3, cont 2, cont 1, cont 0]
    else [(0xFC ||| ((v >>> 30) &&& 1)).toUInt8, cont 4, cont 3, cont 2, cont 1, cont 0]

/-- Interpret the escape sequences of a `#line` file name, given as the bytes
of a string literal without its quotes, as GCC 14 does in every dialect
(black-box tested, lean-c-frontend#345):
* the simple escapes (C11 6.4.4.4), GNU `\e` and `\E` (ESC), and `\(`,
  `\{`, `\[` and `\%`, which are their characters, silently;
* octal escapes of one to three digits and hexadecimal escapes of any
  number of digits, and their delimited forms `\o{...}` and `\x{...}`:
  a value above 0xFF keeps its low eight bits, with a warning; an empty or
  unterminated delimited escape, and `\o` not followed by `{`, are errors;
* universal character names, `\u`, `\U` and `\u{...}`, as UTF-8: one that
  is incomplete or not valid (C11 6.4.3p2) is an error and gives the byte
  0x01, as GCC's does; one above U+10FFFF (up to 0x7FFFFFFF) is a warning,
  in GCC's extended UTF-8;
* named universal characters, `\N{...}`, which are not supported (they
  need the names of Unicode): an error, `unsupported.named-escape`;
* any other escape is its character, with a warning.
With `iso` (an ISO dialect, outside system headers), each GNU escape (`\e`,
`\E`, `\(`, `\{`, `\[`, `\%` and the well-formed delimited ones) is also an
error, as in a literal (`Syntax.Token.gnuOnly`) and as GCC 14's
-pedantic-errors (#626).
The name ends at its first NUL byte, as GCC's does (`"a\0b.c"` names
`a`). -/
def unescapeFileName (bs : ByteArray) (iso : Bool := false) : ByteArray × Array EscapeProblem := Id.run do
  let isOct (b : UInt8) := b ≥ 48 && b ≤ 55
  let isHex (b : UInt8) := (b ≥ 48 && b ≤ 57) || (b ≥ 65 && b ≤ 70) || (b ≥ 97 && b ≤ 102)
  let hexVal (b : UInt8) : Nat :=
    if b ≤ 57 then (b - 48).toNat else if b ≥ 97 then (b - 87).toNat else (b - 55).toNat
  let n := bs.size
  let get (j : Nat) : UInt8 := if j < n then bs[j]! else 0
  let spell (i j : Nat) : String := String.fromUTF8Lossy (bs.extract i j)
  let error (msg : String) : EscapeProblem := (true, "cpp.line", msg)
  let warning (msg : String) : EscapeProblem := (false, "cpp.line", msg)
  let gnu (i j : Nat) : EscapeProblem :=
    error s!"the escape sequence '{spell i j}' requires a GNU dialect"
  let mut o : ByteArray := .empty
  let mut probs : Array EscapeProblem := #[]
  let mut i := 0
  -- Each step consumes at least one byte.
  for _ in [0:n] do
    if i ≥ n then break
    let c := bs[i]!
    if c != 92 || i + 1 ≥ n then
      o := o.push c
      i := i + 1
      continue
    let e := bs[i+1]!
    let simple : Option UInt8 := match e with
      | 39 => some 39 | 34 => some 34 | 63 => some 63 | 92 => some 92
      | 97 => some 7 | 98 => some 8 | 102 => some 12 | 110 => some 10
      | 114 => some 13 | 116 => some 9 | 118 => some 11
      | 101 | 69 => some 27
      | 40 | 123 | 91 | 37 => some e
      | _ => none
    if let some v := simple then
      if iso && (e == 101 || e == 69 || e == 40 || e == 123 || e == 91 || e == 37) then
        probs := probs.push (gnu i (i + 2))
      o := o.push v
      i := i + 2
    else if isOct e || ((e == 120 || e == 111) && get (i + 2) == 123) then
      -- Octal or hexadecimal, plain or delimited. The value is kept modulo
      -- 256, with whether it ever exceeded 0xFF.
      let hex := e == 120
      let delimited := !isOct e
      let digit (b : UInt8) := if hex then isHex b else isOct b
      let start := if delimited then i + 3 else i + 1
      let limit := if delimited || hex then n else min n (i + 4)
      let mut v := 0
      let mut big := false
      let mut j := start
      while j < limit && digit bs[j]! do
        let w := v * (if hex then 16 else 8) + hexVal bs[j]!
        if w > 0xFF then big := true
        v := w % 256
        j := j + 1
      let what := if hex then "hex" else "octal"
      if delimited && get j != 125 then
        probs := probs.push (error s!"'\\{Char.ofNat e.toNat}\{' not terminated with '}' after {spell i j}")
        i := j
      else if delimited && j == start then
        probs := probs.push (error "empty delimited escape sequence")
        i := j + 1
      else
        if iso && delimited then probs := probs.push (gnu i (j + 1))
        if big then probs := probs.push (warning s!"{what} escape sequence out of range")
        o := o.push v.toUInt8
        i := if delimited then j + 1 else j
    else if e == 120 then
      let mut v := 0
      let mut big := false
      let mut j := i + 2
      while j < n && isHex bs[j]! do
        let w := v * 16 + hexVal bs[j]!
        if w > 0xFF then big := true
        v := w % 256
        j := j + 1
      if j == i + 2 then
        probs := probs.push (error "\\x used with no following hex digits")
      else
        if big then probs := probs.push (warning "hex escape sequence out of range")
        o := o.push v.toUInt8
      i := j
    else if e == 111 then
      -- `\o` without `{`: GCC gives a NUL byte, which ends the name.
      probs := probs.push (error "'\\o' not followed by '{'")
      o := o.push 0
      i := i + 2
    else if e == 117 || e == 85 then
      let s0 := i
      let delimited := e == 117 && get (i + 2) == 123
      let start := if delimited then i + 3 else i + 2
      let limit := if delimited then n else min n (start + (if e == 117 then 4 else 8))
      let mut v := 0
      let mut j := start
      while j < limit && isHex bs[j]! do
        v := v * 16 + hexVal bs[j]!
        j := j + 1
      -- The value, or an error (and the byte 0x01).
      let mut value : Option Nat := none
      if delimited then
        if get j != 125 then
          probs := probs.push (error s!"'\\u\{' not terminated with '}' after {spell i j}")
          i := j
        else
          if j == start then probs := probs.push (error "empty delimited escape sequence")
          value := if j == start then none else some v
          if j == start then
            probs := probs.push (error s!"{spell i (j + 1)} is not a valid universal character")
          else if iso then probs := probs.push (gnu i (j + 1))
          i := j + 1
      else if j < start + (if e == 117 then 4 else 8) then
        probs := probs.push (error s!"incomplete universal character name {spell i j}")
        i := j
      else
        value := some v
        i := j
      match value with
      | none => o := o.push 1
      | some cp =>
        let sp := spell s0 i
        if cp > 0x7FFFFFFF then
          probs := probs.push (error s!"{sp} is not a valid universal character")
          o := o.push 1
        else if cp > 0x10FFFF then
          probs := probs.push (warning s!"{sp} is outside the UCS codespace")
          for b in extendedUtf8 cp do o := o.push b
        else if !Syntax.validUcn cp then
          probs := probs.push (error s!"{sp} is not a valid universal character")
          o := o.push 1
        else
          for b in Syntax.encodeUtf8 cp do o := o.push b
    else if e == 78 then
      if get (i + 2) == 123 then
        -- The characters of a name (GCC also reads lower case letters).
        let nameChar (b : UInt8) := (b ≥ 65 && b ≤ 90) || (b ≥ 97 && b ≤ 122) ||
          (b ≥ 48 && b ≤ 57) || b == 32 || b == 45
        let mut j := i + 3
        while j < n && nameChar bs[j]! do j := j + 1
        if get j != 125 then
          probs := probs.push (error s!"'\\N\{' not terminated with '}' after {spell i j}")
          probs := probs.push (error s!"{spell i j} is not a valid universal character")
          i := j
        else
          if j == i + 3 then
            probs := probs.push (error "empty named universal character escape sequence")
          else
            probs := probs.push (true, "unsupported.named-escape",
              s!"the named universal character {spell i (j + 1)} is not supported")
          i := j + 1
      else
        probs := probs.push (error "'\\N' not followed by '{'")
        probs := probs.push (error "incomplete universal character name \\N")
        i := i + 2
      o := o.push 1
    else
      -- GCC spells a byte that is not a printable character in octal.
      let shown := if e > 32 && e < 127 then s!"\\{Char.ofNat e.toNat}" else
        let d := Nat.toDigits 8 e.toNat
        "\\" ++ String.ofList (List.replicate (3 - d.length) '0' ++ d)
      probs := probs.push (warning s!"unknown escape sequence: '{shown}'")
      o := o.push e
      i := i + 2
  -- The name ends at its first NUL byte.
  let stop := ((List.range o.size).find? (o[·]! == 0)).getD o.size
  return (o.extract 0 stop, probs)

/-- A token that the preprocessor computes (`__LINE__`, `__has_include`),
with the spelling range of `at_`, the name it replaces. -/
def mkTok (kind : TK) (text : String) (at_ : Tok) : Tok :=
  { at_ with kind, text, painted := false, enc := .plain, origin := .predefined }

/-- A token of the replacement list of a predefined or command-line macro,
which has no spelling in a file: it takes the range of the macro's name
where it was invoked (`SpellKind.predefined`). -/
@[inline] def fromPredefined (t name : Tok) : Tok :=
  if t.ofile != 0 then t
  else { t with ofile := name.ofile, obeg := name.obeg, oend := name.oend, origin := .predefined }

/-- The C string literal for a text. -/
def quote (s : String) : String := Id.run do
  let mut o := "\""
  for c in s.toList do
    if c == '"' || c == '\\' then o := o.push '\\'
    if c == '\n' then o := o ++ "\\n" else o := o.push c
  return o ++ "\""

/-! ## Files -/

/-- Read a file, once. -/
def readFileCached (path : String) : PPM ω (Option ByteArray) := do
  let st ← get
  if let some r := st.contents.get? path then return r
  let r ← st.host.readFile path
  modify fun st => { st with cold.contents := st.contents.insert path r }
  return r

/-- Whether there is a regular file `path` (`Host.fileExists`). A file read
already exists; a failed read is no answer, since a file that exists but
cannot be read fails it too (#595): the host is asked, so that a file
answers the same before and after a read of it (`__has_embed`). -/
def fileExists (path : String) : PPM ω Bool := do
  let st ← get
  if let some (some _) := st.contents.get? path then return true
  st.host.fileExists path

def realKey (path : String) : PPM ω String := do
  let st ← get
  if let some k := st.realPaths.get? path then return k
  let k ← st.host.realPath path
  modify fun st => { st with cold.realPaths := st.realPaths.insert path k }
  return k

/-- The paths `name` is looked for at, in order (`FileQuery.find`): itself
when absolute; otherwise first in `dir` (with whether a file there is a
system header), then in the search list `dirs` from `start`. Each with
its search directory index and whether it is a system header. -/
def includeCandidates (dirs : Array SearchDir) (name : String) (dir : Option (String × Bool))
    (start : Nat) : Array (String × Option Nat × Bool) := Id.run do
  if name.startsWith "/" then return #[(name, none, false)]
  let mut out := #[]
  if let some (d, sys) := dir then out := out.push (joinPath d name, none, sys)
  for i in [start:dirs.size] do
    let d := dirs[i]!
    out := out.push (joinPath d.path name, some i, d.sys)
  return out

/-- Find an included file for `op` (`FileQuery.find`). `quoted`: `#include
"..."`; `next`: `#include_next`. Returns the path, the search directory
index and whether it is a system header. -/
def findInclude (op name : String) (quoted next : Bool) :
    PPM ω (Option (String × Option Nat × Bool)) := do
  let st ← get
  let cur? := st.files.back?
  -- `#include_next` continues after the directory where the current file
  -- was found; for a file not found through the search list, and in the
  -- main file, it searches the whole list (as GCC does).
  let start := if next then
      match cur?.bind (·.dirIdx) with
      | some i => i + 1
      | none => 0
    else 0
  -- `#include_next` never looks in the current file's directory (GCC: a
  -- file found there continues with the whole search list). The
  -- directory of the current file is also that of a file given with
  -- `-include`: only that file itself is looked for in the working
  -- directory first (`findPreinclude`).
  let absolute := name.startsWith "/"
  let dir := if quoted && !next && !absolute then cur?.map fun cur => (dirOf cur.path, cur.sys) else none
  let start := if absolute then 0 else start
  let mut found := none
  for c in includeCandidates st.cfg.dirs name dir start do
    if ← fileExists c.1 then found := some c; break
  st.host.onQuery (.find op name quoted (dir.map (·.1)) start (found.map (·.1)))
  return found

/-! ## Reading tokens -/

/-- Apply the pending white space to a token. -/
@[noinline] def withPending (pend : Bool) (t : Tok) : Tok :=
  if pend && !t.ws then { t with ws := true } else t

def monthNames : Array String :=
  #["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]

/-- The civil date of a day count since 1970-01-01 (proleptic Gregorian). -/
def civilOfDays (z : Int) : Int × Nat × Nat :=
  let z := z + 719468
  let era := (if z ≥ 0 then z else z - 146096) / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y := yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  ((if m ≤ 2 then y + 1 else y), m.toNat, d.toNat)

def pad2 (n : Nat) : String := if n < 10 then s!"0{n}" else toString n

/-- A step of `nextRaw` on the context stack. -/
inductive RawStep where
  | tok (t : Tok)
  | stop
  | again
  | file

/-- Whether the token `t`, taken from a context, is painted (C11
6.10.3.4p2): an identifier naming a macro whose context is on the stack.
Not inlined (see `pushWhen`). -/
@[noinline] def paints (st : St ω) (t : Tok) : Bool :=
  t.kind == .ident && !t.painted && st.macros.contains t.name && disabled st t.name

/-- `t`, painted when `b`. -/
@[noinline] def paintWhen (b : Bool) (t : Tok) : Tok :=
  if b then { t with painted := true } else t

/-- Take the next token from the innermost context. -/
def rawStep (st : St ω) : RawStep × St ω :=
  let n := st.ctxs.size
  if n == 0 then (.file, st) else
  let top := st.ctxs[n - 1]!
  if top.pos < top.toks.size then
    let t := top.toks[top.pos]!
    let pend := st.pending
    -- An identifier naming a macro whose context is on the stack is
    -- painted (C11 6.10.3.4p2).
    let paint := paints st t
    -- The state is rebuilt before the token is (see `pushWhen`).
    let st := { st with ctxs := st.ctxs.modify (n - 1) (fun c => { c with pos := c.pos + 1 }),
                        pending := false }
    (.tok (paintWhen paint (withPending pend t)), st)
  else if top.barrier then (.stop, st)
  else (.again, { st with ctxs := st.ctxs.pop, pending := st.pending || top.trail,
                          active := deactivate st.active top.macro_,
                          embedAt := if top.embed then none else st.embedAt })

/-- Take the next token of the line buffer. -/
def lineStep (st : St ω) : Option Tok × St ω :=
  if st.lineIdx < st.line.size then
    -- The state is rebuilt before the token is: a branch before the
    -- update would keep the compiler from updating the state in place.
    let t := st.line[st.lineIdx]!
    let pend := st.pending
    let st := { st with lineIdx := st.lineIdx + 1, pending := false }
    (some (withPending pend t), st)
  else (none, st)

/-- The physical line of `f` that its presumed includer goes on at, once a
directive that enters a file (`marker`: a line marker with flag 1;
otherwise an `#include`) has been read, as GCC counts it (#568): the line
after the directive, except when the directive is the file's last logical
line. Then an `#include` without a final new-line (once splices are
removed) goes on at the line after the directive's last line, as if the
new-line were there; a line marker goes on where the end of the file does
(`Src.lastLine`): at the first line of the last logical line (the marker's,
or that of a block comment's end), or at the line after it when it has a
splice or ends in CR LF. -/
def returnLine (f : FileState) (marker : Bool) : Nat :=
  let b := f.src.buf
  if f.lp.pos < b.size then f.lp.line
  else if marker then
    let (first, last) := f.src.lastLine
    if first < f.lp.line then last else f.lp.line
  else if b.size > 0 && rawAt b (b.size - 1) != 10 then f.lp.line + 1
  else f.lp.line

mutual

/-- The next token without macro replacement: from the innermost context,
or from the file. `none` at the end of a barrier context, or at the end of
the current file while arguments are being collected, or at the end of the
input. -/
partial def nextRaw : PPM ω (Option Tok) := do
  repeat
    -- The state is updated in place (`modifyGet`), not copied.
    match ← modifyGet rawStep with
    | .tok t => return some t
    | .stop => return none
    | .again => continue
    | .file => return ← nextFileTok
  return none

/-- The next token of the current line of the current file, reading lines
(and processing directives) as needed. -/
partial def nextFileTok : PPM ω (Option Tok) := do
  repeat
    if let some t ← modifyGet lineStep then return some t
    let st ← get
    if st.files.isEmpty || st.stopped then return none
    if ← readLine then
      -- `#embed` pushes its tokens as a context.
      if !(← get).ctxs.isEmpty then return ← nextRaw
      continue
    -- The end of the current file.
    if (← get).inArgs > 0 || (← get).files.size ≤ (← get).floor then return none
    popFile
  return none

/-- Read the next logical line of the current file into the line buffer,
processing it if it is a directive. `false` at the end of the file. -/
partial def readLine : PPM ω Bool := do
  let st ← get
  let some f := st.files.back? | return false
  if f.lp.pos ≥ f.src.buf.size then return false
  let skipping := match f.conds.back? with
    | some c => !c.active
    | none => false
  let cfg := lexCfgOf st.cfg f
  if skipping then
    let (lp', dir, unterminated, check) := skipLine f.src f.lp cfg.c23 cfg.gnu
    if dir then
      let o := lexLine f.src cfg f.lp
      setLp o.next
      for d in o.diags do
        -- (Also a named universal character name in an identifier, which
        -- is refused, so that a skipped group's `#elif` that is evaluated
        -- never reads one, and one not valid in an identifier, which GCC
        -- 14 rejects in a skipped group too.)
        if d.id == "cpp.unterminated-comment" || refusedIdent d.id then
          let t : Tok := { kind := .other, text := "", sfile := f.fid, sys := f.sys,
                           sline := (Int.ofNat d.line + f.delta).toNat, col := d.col }
          err d.id d.msg (some t)
      directiveKeepingEnds o.toks true
    else
      setLp lp'
      -- An identifier or pp-number that GCC 14 rejects wherever it is
      -- lexed (`refusedIdent`: a universal character name not valid in an
      -- identifier, a combining mark first), on a line that may have one
      -- (`skipLine`): universal character names are formed in translation
      -- phase 3, before conditional inclusion (#628). The line is lexed
      -- for them only; the other diagnostics of a skipped line (an
      -- unterminated literal) are not given, as in GCC, and nor is a named
      -- universal character name, which GCC 14 accepts there when the
      -- name is valid (the frontend cannot tell: it refuses one where the
      -- identifier is read, a directive's included).
      if check then
        let o := lexLine f.src cfg f.lp
        for d in o.diags do
          if refusedIdent d.id && d.id != "unsupported.named-escape" &&
              (d.line < lp'.line || lp'.pos ≥ f.src.buf.size) then
            let t : Tok := { kind := .other, text := "", sfile := f.fid, sys := f.sys,
                             sline := (Int.ofNat d.line + f.delta).toNat, col := d.col }
            err d.id d.msg (some t)
      if let some (line, col) := unterminated then
        let t : Tok := { kind := .other, text := "", sfile := f.fid, sys := f.sys,
                         sline := (Int.ofNat line + f.delta).toNat, col }
        err "cpp.unterminated-comment" "unterminated comment" (some t)
    return true
  let o := lexLine f.src cfg f.lp
  if o.eof then return false
  setLp o.next
  if !st.poisoned.isEmpty then checkPoisoned o.toks
  for d in o.diags do
    let t : Tok := { kind := .other, text := "", sfile := f.fid, sys := f.sys,
                     sline := (Int.ofNat d.line + f.delta).toNat, col := d.col }
    report (if d.warning then .warning else .error) d.id d.msg (some t)
  if o.toks.isEmpty then return true
  if o.toks[0]!.isHash then
    directiveKeepingEnds o.toks false
    return true
  if let some u := o.unterminated then
    let t : Tok := { kind := .other, text := "", sfile := f.fid, sys := f.sys,
                     sline := (Int.ofNat u.line + f.delta).toNat, col := u.col }
    warn u.id u.msg (some t)
  modify fun st => { st with line := o.toks, lineIdx := 0 }
  modifyFile fun f => if f.conds.isEmpty then { f with mi := .invalid } else f
  return true

/-- `#pragma GCC poison` (GCC): a poisoned identifier written in the
source after the pragma is an error, wherever it is in active text
(directives and macro arguments included), except in another `#pragma GCC
poison`. A use that comes from a macro defined before the pragma is not. -/
partial def checkPoisoned (ts : Array Tok) : PPM ω Unit := do
  let word (i : Nat) := (ts[i]?.map fun t => if t.kind == .ident then t.text else "").getD ""
  if (ts[0]?.map (·.isHash)).getD false && word 1 == "pragma" && word 2 == "GCC" &&
      word 3 == "poison" then return
  for t in ts do
    if t.kind == .ident && (← get).poisoned.contains t.name then
      err "cpp.poisoned" s!"attempt to use poisoned \"{t.text}\"" (some t)

partial def setLp (lp : LexPos) : PPM ω Unit :=
  modify fun st => { st with files := st.files.modify (st.files.size - 1) fun f => { f with lp } }

/-- Enter a file included from `i` (an `#include`, `-include` or a line
marker with flag 1), in the chain of presumed includers (`Includer`): below
GCC's depth 0 (`Cold.endsPastChain`), the file has no includer to return
to, and the depth goes up by one (#558). -/
partial def pushIncluder (i : Includer) : PPM ω Unit :=
  modify fun st =>
    if st.cold.endsPastChain > 0 then { st with cold.endsPastChain := st.cold.endsPastChain - 1 }
    else { st with cold.includers := st.includers.push i }

/-- Leave the current file at its end. -/
partial def popFile : PPM ω Unit := do
  let st ← get
  let some f := st.files.back? | return
  for c in f.conds.reverse do
    err "cpp.unterminated-conditional" s!"unterminated #{c.tok.text}" (some c.tok)
  if let .closed g := f.mi then
    modify fun st => { st with cold.guards := st.guards.insert f.key g }
  modify fun st => { st with files := st.files.pop, line := #[], lineIdx := 0 }
  let st ← get
  if let some g := st.files.back? then
    if st.cfg.track then
      modify fun st => { st with tr.trackIncls := st.trackIncls.push (st.trackOuts.size, g.ofid + 1, g.inst) }
    -- The includer goes on in the presumed file at the end of the chain of
    -- includers (#538), at the line recorded there: its own presumed file,
    -- at the line after the `#include`, unless line markers in the file
    -- left entered files open or returned past it. With an empty chain (a
    -- line marker with flag 2 returned to the includer's includer), as GCC
    -- does, in the file's last presumed file and system-header state, at
    -- its last line (or the line after its last line marker, if later).
    -- (A `-include` file's includer is `<command-line>`: the main file
    -- then starts as it would have, at its first line.)
    let (g, back) := match st.includers.back? with
      | some i => if i.cmdLine then (g, true) else
        ({ g with fid := i.fid, sys := i.sys, mapLine := g.lp.line,
                  delta := Int.ofNat i.line - Int.ofNat g.lp.line }, true)
      | none =>
        -- The last line, as GCC counts it (#538, #556): the first line of
        -- the last logical line, or the line after it when that has a
        -- splice or ends in CR LF (`Src.lastLine`); the line after the last
        -- line marker when that marker is the last logical line (or after
        -- it), which a splice in the marker does not move.
        let (first, last) := f.src.lastLine
        let line := (Int.ofNat (if first < f.mapLine then f.mapLine else last) + f.delta).toNat
        ({ g with fid := f.fid, sys := f.sys, mapLine := g.lp.line,
                  delta := Int.ofNat line - Int.ofNat g.lp.line }, false)
    modify fun st => { st with files := st.files.set! (st.files.size - 1) g,
                               cold.includers := st.includers.pop,
                               cold.endsPastChain := st.cold.endsPastChain +
                                 (if st.includers.isEmpty then 1 else 0) }
    let line := (Int.ofNat g.lp.line + g.delta).toNat
    if f.kind != .preinclude || g.kind != .preinclude then
      modify fun st => { st with w := if back then st.w.leave st.names g.fid line g.sys
                                      else st.w.marker st.names g.fid line g.sys }
      checkOutput none

/-- The next token after macro replacement. -/
partial def nextExpanded : PPM ω (Option Tok) := do
  repeat
    let some t ← nextRaw | return none
    if t.kind != .ident || t.painted then return some t
    let st ← get
    let some m := st.macros.get? t.name |
      if st.inIf && t.text == "defined" then return some (← evalDefined t)
      return some t
    if m.builtin != .none then
      match ← builtin m t with
      | some r => return some r
      | none => continue
    if m.fnLike then
      if !(← lookParen) then return some t
      modify fun st => { st with tr.argLines := #[] }
      match ← collectArgs m t with
      | some (args, omitted, close) =>
        extendOuter t close
        let k0 := (← get).exps.size
        expandFn m t args omitted close
        -- The `#pragma` lines between the arguments are in the range of
        -- the outermost invocation (as the record `Tok.brec` of a token).
        let st ← get
        if st.cfg.track && !st.argLines.isEmpty then
          let top := outermostRec st.exps k0
          let lines := st.argLines
          modify fun st => { st with tr.argLines := #[],
                                     tr.trackDirect := lines.foldl (init := st.trackDirect)
                                       fun d k => d.push (k, top) }
      | none =>
        modify fun st => { st with tr.argLines := #[] }
        return some t
    else expandObj m t
  return none

/-- Is the next token `(`? If not, it is pushed back. As in GCC, a
directive line between the name and the `(` ends the search: the name is
not an invocation, and what the directive writes (a `#pragma` line) comes
after it. -/
partial def lookParen : PPM ω Bool := do
  let before := (← get).directives
  modify fun st => { st with inArgs := st.inArgs + 1, lookahead := st.lookahead + 1 }
  let n? ← nextRaw
  modify fun st => { st with inArgs := st.inArgs - 1, lookahead := st.lookahead - 1 }
  let crossed := (← get).directives != before
  match n? with
  | none => return false
  | some n =>
    if n.isPunct "(" && !crossed then
      flushDeferred
      return true
    pushBack n
    return false

partial def pushBack (t : Tok) : PPM ω Unit :=
  modify fun st => { st with ctxs := st.ctxs.push { toks := #[t] } }

/-- Collect the arguments of an invocation of `m` (the `(` has been read).
Returns the arguments, whether the variable arguments were omitted, and
the closing `)`. -/
partial def collectArgs (m : Macro) (name : Tok) :
    PPM ω (Option (Array (Array Tok) × Bool × Tok)) := do
  modify fun st => { st with inArgs := st.inArgs + 1 }
  let mut args : Array (Array Tok) := #[]
  let mut cur : Array Tok := #[]
  let mut depth := 0
  let mut ok := false
  let mut close := name
  repeat
    let some t ← nextRaw | break
    if t.kind == .punct then
      if t.text == "(" then depth := depth + 1
      else if t.text == ")" then
        if depth == 0 then
          args := args.push cur
          ok := true
          close := t
          break
        depth := depth - 1
      else if t.text == "," && depth == 0 &&
          !(m.variadic && args.size + 1 ≥ m.params.size) then
        args := args.push cur
        cur := #[]
        continue
    cur := cur.push t
  modify fun st => { st with inArgs := st.inArgs - 1 }
  if !ok then
    err "cpp.unterminated-arguments" s!"unterminated argument list invoking macro '{m.name}'"
      (some name)
    return none
  if m.params.isEmpty && args.size == 1 && args[0]!.isEmpty then args := #[]
  let mut omitted := false
  if m.variadic && args.size + 1 == m.params.size then
    args := args.push #[]
    omitted := true
  if args.size != m.params.size then
    let k := m.params.size - (if m.variadic then 1 else 0)
    let msg := if args.size > m.params.size then
        s!"macro '{m.name}' passed {args.size} arguments, but takes just {m.params.size}"
      else s!"macro '{m.name}' requires {k} arguments, but only {args.size} given"
    err "cpp.macro-arguments" msg (some name)
    return none
  -- The arguments of a macro whose name comes from a replacement are at
  -- the position of the outermost invocation (this is what `__LINE__`
  -- sees, as in GCC).
  if name.exp != 0 then
    args := args.map fun a => a.map fun t =>
      { t with pfile := name.pfile, pline := name.pline, pcol := name.pcol, site := name.site }
  return some (args, omitted, close)

/-- Macro-replace tokens on their own. Returns the result and the white
space that its end passes on. With `ifAts` (a `#if` condition, `evalCond`),
`St.ifAts` is set to where the outermost invocation of each token of the
result ends as far as it is read when the token is produced (#642). -/
partial def expandList (ts : Array Tok) (at_ : Tok) (ifAts := false) : PPM ω (Array Tok × Bool) := do
  let st ← get
  if st.nesting ≥ st.cfg.limits.maxNesting then
    fatal "cpp.expansion-depth"
      s!"macro arguments nested more than {st.cfg.limits.maxNesting} deep" (some at_)
  let savedPending := st.pending
  set { st with ctxs := st.ctxs.push { toks := ts, barrier := true }, pending := false,
                cold.nesting := st.nesting + 1 }
  let mut out : Array Tok := #[]
  let mut ats : Array (Option (Nat × Nat)) := #[]
  repeat
    let some t ← nextExpanded | break
    out := out.push t
    -- The latest closing `)` read so far of an invocation in the chain of
    -- the token's outermost invocation (`St.ifEnds`): GCC 14 evaluates a
    -- `#if` condition as its tokens are produced, before it reads further.
    -- Only a character constant's diagnostics are placed so (`evalCond`).
    if ifAts then
      if t.exp == 0 || t.kind != .char then ats := ats.push none
      else
        let st ← get
        ats := ats.push ((st.ifEnds.find? (·.1 == (t.pfile, t.pline, t.pcol))).map (·.2))
  if ifAts then modify fun st => { st with ifAts := ats }
  let trail := (← get).pending
  modify fun st => { st with ctxs := st.ctxs.pop, pending := savedPending, cold.nesting := st.nesting - 1 }
  return (out, trail)

/-- The first token of the macro replacement of `ts`, with the tokens of
`ts` that it did not read: a function-like macro's invocation is read
whole, from `ts` only, and the rest of the replacement that gave the token
is dropped (a GNU line marker's file name, #557). -/
partial def expandFirst (ts : Array Tok) (at_ : Tok) : PPM ω (Option Tok × Array Tok) := do
  let st ← get
  if st.nesting ≥ st.cfg.limits.maxNesting then
    fatal "cpp.expansion-depth"
      s!"macro arguments nested more than {st.cfg.limits.maxNesting} deep" (some at_)
  let savedPending := st.pending
  let n0 := st.ctxs.size
  set { st with ctxs := st.ctxs.push { toks := ts, barrier := true }, pending := false,
                cold.nesting := st.nesting + 1 }
  let t? ← nextExpanded
  let st ← get
  -- The barrier context stays at `n0` (it is never popped by reading);
  -- the contexts after it are what is left of replacements (and a token
  -- that `lookParen` pushed back), and are dropped.
  let bar := st.ctxs[n0]!
  let rest := bar.toks.extract bar.pos bar.toks.size
  let active := (st.ctxs.extract (n0 + 1) st.ctxs.size).foldl
    (fun a c => deactivate a c.macro_) st.active
  set { st with ctxs := st.ctxs.extract 0 n0, active, pending := savedPending,
                cold.nesting := st.nesting - 1 }
  return (t?, rest)

/-- Run `x` with `_Pragma` kept as an identifier (`Cold.keepPragma`): in
the operands of a directive that GCC does not carry it out in. -/
partial def keepingPragma (x : PPM ω α) : PPM ω α := do
  modify fun st => { st with cold.keepPragma := st.cold.keepPragma + 1 }
  try x finally modify fun st => { st with cold.keepPragma := st.cold.keepPragma - 1 }

/-- Push a replacement as a context. -/
partial def pushExpansion (m : Macro) (ts : Array Tok) (trail : Bool) (name : Tok) : PPM ω Unit := do
  addWork ts.size name
  modify fun st => { st with ctxs := st.ctxs.push { toks := ts, macro_ := m.name, trail },
                             active := st.active.insert m.name (st.active.getD m.name 0 + 1) }

/-- Replace an object-like macro. -/
partial def expandObj (m : Macro) (name : Tok) : PPM ω Unit := do
  let rec_ ← newExp m.name name
  if m.hasPaste then
    let (ts, trail) ← substitute m name rec_ #[] false m.items true (← ST.mkRef #[])
    pushExpansion m ts (trail || (ts.isEmpty && name.ws)) name
  else
    let ts := m.body.mapIdx fun i t =>
      let t := fromPredefined t name
      { t with ws := if i == 0 then name.ws else t.ws, pfile := name.pfile, pline := name.pline,
               pcol := name.pcol, exp := rec_, site := name.site }
    pushExpansion m ts (ts.isEmpty && name.ws) name

/-- Replace a function-like macro. -/
partial def expandFn (m : Macro) (name : Tok) (args : Array (Array Tok)) (omitted : Bool)
    (close : Tok) : PPM ω Unit := do
  let rec_ ← newExp m.name name (close? := some close)
  if close.exp == 0 then
    modify fun st =>
      let st := { st with tr := noteEnd (st.cfg.track && st.argPrescan == 0) name close st.tr }
      if !st.inIf then st else
      let k := (name.pfile, name.pline, name.pcol)
      let e := (close.pline, close.pcol)
      match st.ifEnds.findIdx? (·.1 == k) with
      | some j =>
        let (l0, c0) := st.ifEnds[j]!.2
        if l0 < e.1 || (l0 == e.1 && c0 < e.2) then { st with ifEnds := st.ifEnds.set! j (k, e) } else st
      | none => { st with ifEnds := st.ifEnds.push (k, e) }
  let cache ← ST.mkRef (Array.replicate args.size none)
  let (ts, trail) ← substitute m name rec_ args omitted m.items true cache
  pushExpansion m ts (trail || (ts.isEmpty && name.ws)) name

/-- Paste two tokens (C11 6.10.3.3p3). -/
partial def paste (l r : Tok) (op : Tok) (rec_ : Nat) : PPM ω (Array Tok) := do
  if l.kind == .placemarker then return #[{ r with ws := l.ws }]
  if r.kind == .placemarker then return #[l]
  let text := l.text ++ r.text
  let st ← get
  let (ts, ds, unterminated) := lexText text { trigraphs := false, c23 := st.cfg.c23, unicodePrefixes := st.cfg.dialect.hasUnicodeLiterals, gnu := st.cfg.dialect.gnu, sfile := l.sfile, encoded := l.nonUtf8 || r.nonUtf8 }
  if ts.size == 1 && ts[0]!.text == text && ds.isEmpty && !unterminated &&
      ts[0]!.kind != .other then
    -- The range of the `##` and its operands in the replacement list, from
    -- the first operand of its chain of pastes (`compileBody`).
    return #[{ l with kind := ts[0]!.kind, text, painted := false, exp := rec_,
                      enc := Tok.encIf (l.nonUtf8 || r.nonUtf8) ts[0]!.enc,
                      ofile := op.ofile, obeg := op.obeg, oend := op.oend, origin := .pasted }]
  err "cpp.invalid-paste"
    s!"pasting \"{l.text}\" and \"{r.text}\" does not give a valid preprocessing token"
    (some { l with exp := rec_ })
  return #[l, { r with ws := true }]

/-- An argument, macro-replaced (C11 6.10.3.1p1), with its first token
taken to have no white space before it. Each argument of an invocation is
replaced at most once, however many times its parameter occurs (and
`__VA_OPT__` looks at it), so that a macro with side effects such as
`__COUNTER__` is replaced once, as in GCC. -/
partial def expandArgOnce (cache : ST.Ref ω (Array (Option (Array Tok × Bool))))
    (args : Array (Array Tok)) (i : Nat) (name : Tok) : PPM ω (Array Tok × Bool) := do
  if let some (some r) := (← cache.get)[i]? then return r
  let a := args[i]!
  let a := if a.isEmpty then a else a.modify 0 fun t => { t with ws := false }
  modify fun st => { st with argPrescan := st.argPrescan + 1 }
  let r ← expandList a name
  modify fun st => { st with argPrescan := st.argPrescan - 1 }
  cache.modify fun c => if i < c.size then c.set! i (some r) else c
  return r

/-- Argument substitution, `#`, `##` and `__VA_OPT__` (C11 6.10.3.1 to
6.10.3.3, C23 6.10.4.1). Returns the replacement (without placemarkers
when `top`) and the white space that its end passes on. `cache` holds the
arguments already macro-replaced (`expandArgOnce`). -/
partial def substitute (m : Macro) (name : Tok) (rec_ : Nat) (args : Array (Array Tok))
    (omitted : Bool) (items : Array BItem) (top : Bool)
    (cache : ST.Ref ω (Array (Option (Array Tok × Bool)))) : PPM ω (Array Tok × Bool) := do
  let st ← get
  let gnu := st.cfg.dialect.gnu
  let place (ws : Bool) : Tok := { name with kind := .placemarker, text := "", ws, exp := rec_ }
  let fromBody (t : Tok) : Tok :=
    let t := fromPredefined t name
    { t with pfile := name.pfile, pline := name.pline, pcol := name.pcol, exp := rec_,
             painted := t.painted, site := name.site }
  -- Argument records, one per expansion record of the argument's tokens.
  let mut argRecs : HashMap Nat Nat := {}
  let mut out : Array Tok := #[]
  let mut pend := false
  let mut pasteOp : Option Tok := none
  let mut first := top
  let vaIdx := m.params.size - 1
  for item in items do
    -- The sequence this item contributes, and the white space for its first
    -- token.
    let mut seq : Array Tok := #[]
    let mut fromArg := false
    match item with
    | .paste t =>
      -- In a predefined or command-line macro, the range is the macro
      -- name's.
      pasteOp := some (fromPredefined t name)
      continue
    | .tok t =>
      seq := #[{ fromBody t with ws := if first then name.ws else t.ws }]
    | .param i p raw =>
      let pws := if first then name.ws else p.ws
      fromArg := true
      if raw then
        let a := args[i]!
        -- GNU: `, ## __VA_ARGS__` removes the comma when the variable
        -- arguments are omitted (or, in GNU dialects, when they are empty
        -- and they are the only parameter); otherwise the arguments
        -- follow the comma without pasting.
        if pasteOp.isSome && m.variadic && i == vaIdx && (out.back?.map (·.isPunct ",")).getD false then
          pasteOp := none
          if omitted || (gnu && m.params.size == 1 && a.isEmpty) then
            out := out.pop
            first := false
            continue
          seq := a
        else
          seq := if a.isEmpty then #[place pws] else a.modify 0 fun t => { t with ws := pws }
      else
        let (e, trail) ← expandArgOnce cache args i name
        -- The white space of the parameter goes to the first token.
        let e := if pws && !e.isEmpty then e.modify 0 fun t => { t with ws := true } else e
        if e.isEmpty then
          pend := pend || pws || trail
          first := false
          continue
        seq := e
        -- The white space after the argument passes to the next token.
        out ← appendSeq out (← adjustArgs seq) pend pasteOp
        pasteOp := none
        pend := trail
        first := false
        continue
    | .str i p =>
      let (s, bad) := stringify args[i]!
      if bad then warn "cpp.invalid-stringify" "invalid string literal, ignoring final '\\'" (some name)
      -- A stringified token is new: it is in a system header when the macro name is.
      let q := fromBody p
      seq := #[{ q with kind := .string, text := s, sys := name.sys, origin := .stringised,
                        enc := Tok.encIf (args[i]!.any (·.nonUtf8)) .plain,
                        ws := if first then name.ws else p.ws }]
    | .vaopt its p raw =>
      let pws := if first then name.ws else p.ws
      let va ← vaExpanded vaIdx args
      if va.isEmpty then
        if raw then seq := #[place pws]
        else
          pend := pend || pws
          first := false
          continue
      else
        let (r, trail) ← substitute m name rec_ args omitted its false cache
        let r := if r.isEmpty then (if raw then #[place pws] else #[]) else
          r.modify 0 fun t => { t with ws := pws }
        if r.isEmpty then
          pend := pend || pws || trail
          first := false
          continue
        seq := r
    | .strVaopt its p =>
      let va ← vaExpanded vaIdx args
      let r ← if va.isEmpty then pure #[] else
        (·.1) <$> substitute m name rec_ args omitted its false cache
      let (s, _) := stringify r
      -- A stringified token is new: it is in a system header when the macro name is.
      let q := fromBody p
      seq := #[{ q with kind := .string, text := s, sys := name.sys, origin := .stringised,
                        enc := Tok.encIf (r.any (·.nonUtf8)) .plain,
                        ws := if first then name.ws else p.ws }]
    first := false
    if fromArg then
      let (seq', recs) ← adjustArgsWith seq argRecs
      argRecs := recs
      seq := seq'
    out ← appendSeq out seq pend pasteOp
    pasteOp := none
    pend := false
  if !top then return (out, pend)
  -- Remove the placemarkers, passing their white space on.
  let mut res : Array Tok := Array.mkEmpty out.size
  let mut carry := false
  for t in out do
    if t.kind == .placemarker then carry := carry || t.ws
    else
      res := res.push (if carry && !t.ws then { t with ws := true } else t)
      carry := false
  return (res, pend || carry)
where
  vaExpanded (vaIdx : Nat) (args : Array (Array Tok)) : PPM ω (Array Tok) := do
    match args[vaIdx]? with
    | some a => if a.isEmpty then return #[] else return (← expandArgOnce cache args vaIdx name).1
    | none => return #[]
  adjustArgs (seq : Array Tok) : PPM ω (Array Tok) := do
    return (← adjustArgsWith seq {}).1
  /-- Tokens of an argument: at the invocation's position, with an argument
  record. -/
  adjustArgsWith (seq : Array Tok) (recs : HashMap Nat Nat) : PPM ω (Array Tok × HashMap Nat Nat) := do
    let mut recs := recs
    let mut out := Array.mkEmpty seq.size
    for t in seq do
      if t.kind == .placemarker then
        out := out.push t
        continue
      let r ← match recs.get? t.exp with
        | some r => pure r
        | none =>
          let r ← newExp m.name name (arg := true) (inner := t.exp) (inv := rec_)
          recs := recs.insert t.exp r
          pure r
      out := out.push { t with pfile := name.pfile, pline := name.pline, pcol := name.pcol, exp := r,
                                site := name.site }
    return (out, recs)
  /-- Append a sequence, pasting its first token to the last one when a
  `##` precedes it. -/
  appendSeq (out seq : Array Tok) (pend : Bool) (pasteOp : Option Tok) : PPM ω (Array Tok) := do
    if seq.isEmpty then return out
    let seq := if pend then seq.modify 0 fun t => { t with ws := true } else seq
    match pasteOp, out.back? with
    | some op, some l =>
      let rec_ := (seq[0]!).exp
      let pasted ← paste l seq[0]! op (if l.kind == .placemarker then rec_ else l.exp)
      return out.pop ++ pasted ++ seq.extract 1 seq.size
    | _, _ => return out ++ seq

/-- `defined X` or `defined ( X )` in `#if` (C11 6.10.1p1). -/
partial def evalDefined (t : Tok) : PPM ω Tok := do
  let some a ← nextRaw | err "cpp.defined" "operator \"defined\" requires an identifier" (some t); return mkTok .number "0" t
  let (nameTok, paren) ← if a.isPunct "(" then
      match ← nextRaw with
      | some b => pure (b, true)
      | none => pure (a, true)
    else pure (a, false)
  if nameTok.kind != .ident then
    err "cpp.defined" "operator \"defined\" requires an identifier" (some nameTok)
    return mkTok .number "0" t
  if paren then
    match ← nextRaw with
    | some c => if !c.isPunct ")" then
        err "cpp.defined" "missing ')' after \"defined\"" (some c)
        pushBack c
    | none => err "cpp.defined" "missing ')' after \"defined\"" (some nameTok)
  let d ← definedForIf nameTok.name
  return mkTok .number (if d then "1" else "0") t

/-- Whether a name is defined, for `defined` and `#ifdef`. -/
partial def definedForIf (n : String) : PPM ω Bool := do
  let st ← get
  match st.macros.get? n with
  | some m =>
    if m.builtin != .none && m.builtin != .hasBuiltin && m.builtin != .hasFeature &&
        m.builtin != .hasExtension then
      if st.host.query?.isSome then
        return ((← query s!"defined({n})").getD 1) != 0
    return true
  | none => return false

/-- Ask a `__has_*` query of the configured answerer. -/
partial def query (q : String) : PPM ω (Option Int) := do
  let st ← get
  if let some r := st.answers.get? q then return r
  match st.host.query? with
  | none => return none
  | some f =>
    let r ← f q
    modify fun st => { st with cold.answers := st.answers.insert q r }
    return r

/-- The operand of a `__has_*` operator: the tokens between the
parentheses. -/
partial def operand (t : Tok) : PPM ω (Option (Array Tok)) := do
  let some a ← nextRaw | err "cpp.has-operator" s!"missing '(' after \"{t.text}\"" (some t); return none
  if !a.isPunct "(" then
    err "cpp.has-operator" s!"missing '(' after \"{t.text}\"" (some a)
    pushBack a
    return none
  let mut depth := 0
  let mut out := #[]
  repeat
    let some b ← nextRaw |
      err "cpp.has-operator" s!"missing ')' after \"{t.text}\" operand" (some t); return none
    if b.isPunct "(" then depth := depth + 1
    if b.isPunct ")" then
      if depth == 0 then
        modify fun st => { st with tr.lastClose := some b }
        break
      depth := depth - 1
    out := out.push b
  return some out

/-- A header name from a directive's or operator's operand (C11 6.10.2p4):
a header-name token, or tokens that macro-replace to a string literal or to
`<` ... `>`. Returns the name and whether it was `"..."`, and the tokens
after it. -/
partial def headerName (ts : Array Tok) (at_ : Tok) : PPM ω (Option (String × Bool × Array Tok)) := do
  let some h := ts[0]? | return none
  -- A name that is not UTF-8 cannot be looked up as the host would.
  let refuse {α : Type} (b : Tok) : PPM ω α := do
    refuseNonUtf8 b
    modify fun st => { st with stopped := true }
    throw (IO.userError abortMessage)
  if h.kind == .header && h.nonUtf8 then refuse h
  if h.kind == .header then
    return some ((h.text.drop 1).dropEnd 1 |>.toString, h.text.startsWith "\"", ts.extract 1 ts.size)
  let (es, _) ← keepingPragma (expandList ts at_)
  let some e := es[0]? | return none
  if e.kind == .string && e.nonUtf8 then refuse e
  if e.kind == .string && e.text.startsWith "\"" then
    return some (stringContents e, true, es.extract 1 es.size)
  if e.isPunct "<" then
    let mut s := ""
    let mut i := 1
    let mut closed := false
    while i < es.size do
      let x := es[i]!
      if x.isPunct ">" then
        closed := true
        break
      -- White space is kept, also just after `<` (GCC: `< h.h>` names
      -- ` h.h`).
      if x.nonUtf8 then refuse x
      if x.ws then s := s.push ' '
      s := s ++ x.text
      i := i + 1
    if closed then return some (s, false, es.extract (i + 1) es.size)
  return none

/-- The text of a `__has_attribute`-like operand, after macro
replacement. -/
partial def attrOperand (ts : Array Tok) (at_ : Tok) : PPM ω String := do
  let (es, _) ← expandList ts at_
  return String.join (es.toList.map (·.text))

/-- The macros that the preprocessor computes. `none` when the token is
consumed (`_Pragma`). -/
partial def builtin (m : Macro) (t : Tok) : PPM ω (Option Tok) := do
  modify fun st => { st with tr.lastClose := none }
  let r? ← builtinCore m t
  -- A computed token has a record of its own for its provenance
  -- (`Tok.brec`), not in `exp`: the diagnostics give no expansion note for
  -- it. Its range is through the `)` of its operand, if it has one.
  let st ← get
  match r? with
  | some r =>
    if !st.cfg.track || st.inIf || m.builtin == .none then return r?
    return some { r with brec := ← newExp m.name t (close? := st.lastClose) }
  | none => return none

partial def builtinCore (m : Macro) (t : Tok) : PPM ω (Option Tok) := do
  let st ← get
  match m.builtin with
  | .file =>
    -- A name that is not UTF-8 keeps its bytes (`Cold.nonUtf8Names`).
    match st.cold.nonUtf8Names.get? t.pfile with
    | some raw => return some { mkTok .string (quote raw) t with enc := .nonUtf8 }
    | none => return some (mkTok .string (quote (st.names[t.pfile]?.getD "")) t)
  | .line => return some (mkTok .number (toString t.pline) t)
  | .counter =>
    modify fun st => { st with cold.counter := st.counter + 1 }
    return some (mkTok .number (toString st.counter) t)
  | .date => return some (mkTok .string st.cfg.date t)
  | .time => return some (mkTok .string st.cfg.time t)
  | .timestamp =>
    let path := (st.files.back?.map (·.path)).getD ""
    return some (mkTok .string (← st.host.timestamp path) t)
  | .includeLevel =>
    -- The depth of the chain of presumed includers, which line markers
    -- with flags 1 and 2 change too (#558), as GCC counts it: the end of
    -- an included file with an empty chain counts as a return as well, and
    -- a negative count is written as an `unsigned int` (GCC 13 to 15).
    let lvl : Int := Int.ofNat st.includers.size - Int.ofNat st.cold.endsPastChain
    let v := if lvl < 0 then (lvl + 4294967296).toNat else lvl.toNat
    return some (mkTok .number (toString v) t)
  | .baseFile => return some (mkTok .string (quote st.baseFile) t)
  | .fileName =>
    let raw? := st.cold.nonUtf8Names.get? t.pfile
    let n := raw?.getD (st.names[t.pfile]?.getD "")
    let base := match n.revFind? (· == '/') with
      | some p => n.extract (p.next?.getD p) n.endPos
      | none => n
    -- In a name that is not UTF-8, the base name's own bytes decide
    -- (`"\xE9/\u00E9.c"` gives `"é.c"`).
    match raw? with
    | some _ =>
      let bytes := Str.decodeNonUtf8 base
      match String.fromUTF8? bytes with
      | some b => return some (mkTok .string (quote b) t)
      | none => return some { mkTok .string (quote base) t with enc := .nonUtf8 }
    | none => return some (mkTok .string (quote base) t)
  | .pragma =>
    -- In an argument being replaced before substitution, `_Pragma` is
    -- kept, and carried out where the argument is rescanned (GCC: once for
    -- each use of the parameter).
    if st.argPrescan > 0 then return some { t with painted := false }
    -- In the operands of `#if`, `#include`, `#line` and line markers GCC
    -- keeps `_Pragma` as it is (an invalid file name, header name or
    -- expression), and does not carry it out.
    if st.cold.keepPragma > 0 then return some t
    pragmaOperator t
    return none
  | .hasInclude | .hasIncludeNext | .hasEmbed =>
    if !st.inIf then
      err "cpp.has-operator" s!"\"{t.text}\" used outside of a preprocessing directive" (some t)
    let some ops ← operand t | return some (mkTok .number "0" t)
    let some (name, quoted, rest) ← headerName ops t |
      err "cpp.has-operator" s!"operator \"{t.text}\" requires a header name" (some t)
      return some (mkTok .number "0" t)
    -- Only `__has_embed` takes more than the header name (its parameters).
    if m.builtin != .hasEmbed && !rest.isEmpty then
      err "cpp.has-operator" s!"missing ')' after \"{t.text}\" operand" (some rest[0]!)
      return some (mkTok .number "0" t)
    -- In the main file, `__has_include_next` is `__has_include`, as
    -- `#include_next` is `#include` there (#594); GCC does not warn for the
    -- operator.
    let inMain := ((← get).files.back?.map (·.kind == .main)).getD false
    let found ← findInclude t.text name quoted (m.builtin == .hasIncludeNext && !inMain)
    if m.builtin == .hasEmbed then
      let v ← match found with
        | none => pure 0
        | some (p, _, _) => embedAvailability p rest t
      return some (mkTok .number (toString v) t)
    return some (mkTok .number (if found.isSome then "1" else "0") t)
  | .hasAttribute | .hasCAttribute | .hasCppAttribute | .hasBuiltin | .hasFeature
  | .hasExtension =>
    let some ops ← operand t | return some (mkTok .number "0" t)
    -- `__has_builtin`, `__has_feature` and `__has_extension` are those of
    -- the frontend's features header for both preprocessors, whose
    -- operand is pasted, not macro-replaced (`Features.lean`).
    let frontendOnly := m.builtin == .hasBuiltin || m.builtin == .hasFeature ||
      m.builtin == .hasExtension
    let a ← if frontendOnly then pure (String.join (ops.toList.map (·.text)))
      else attrOperand ops t
    let local_ : Nat := match m.builtin with
      | .hasAttribute => hasAttribute a
      | .hasCAttribute => hasCAttribute a
      | .hasBuiltin => hasBuiltin st.cfg.target a st.cfg.noLibcBuiltins st.cfg.elementwiseBuiltins
        st.cfg.noAllocaBuiltins
      | .hasFeature => hasFeature a
      | .hasExtension => hasExtension a st.cfg.noAtomics
      | _ => 0
    let v ← match st.host.query? with
      | some _ =>
        if frontendOnly then pure (Int.ofNat local_)
        else pure ((← query s!"{t.text}({a})").getD (Int.ofNat local_))
      | none => pure (Int.ofNat local_)
    return some (mkTok .number (toString v) t)
  | .none => return some t

/-- `_Pragma ( string-literal )` (C11 6.10.9). -/
partial def pragmaOperator (t : Tok) : PPM ω Unit := do
  let bad (at_ : Tok) : PPM ω Unit :=
    err "cpp.pragma-operator" "_Pragma takes a parenthesized string literal" (some at_)
  -- The operand is macro-replaced (GCC accepts `_Pragma(ARG)` with `ARG`
  -- a string literal).
  let some a ← nextExpanded | bad t
  if !a.isPunct "(" then pushBack a; bad a; return
  let some s ← nextExpanded | bad t
  if s.kind != .string then pushBack s; bad s; return
  let some c ← nextExpanded | bad t
  if !c.isPunct ")" then pushBack c; bad c; return
  -- Its provenance: the range of `_Pragma ( ... )` where it is spelled (in
  -- the file, or in one replacement list), and outside every macro
  -- invocation a record of its own (`Tok.brec`).
  let st ← get
  let src ← if !st.cfg.track then pure t else do
    extendOuter t c
    -- The `)` may come from a macro invoked where `_Pragma` is (`#define
    -- R )`): then the range is through that invocation.
    let exps := (← get).exps
    let (cf, _, ce) := if c.exp == t.exp then (c.ofile, c.obeg, c.oend)
      else if t.exp == 0 then outerRange exps c else (0, 0, 0)
    let oend := if cf == t.ofile && t.oend ≤ ce then ce else t.oend
    let brec ← if t.exp == 0 then newExp "_Pragma" t (close? := some { c with ofile := t.ofile, oend, exp := t.exp })
      else pure 0
    pure { t with oend, origin := .pragma, brec }
  -- Remove the encoding prefix and the quotes, and undo the escapes.
  let text := destringise (stringContents s)
  let st ← get
  let (ts, ds, _) := lexText text { trigraphs := false, c23 := st.cfg.c23, unicodePrefixes := st.cfg.dialect.hasUnicodeLiterals, gnu := st.cfg.dialect.gnu, sfile := t.sfile, encoded := s.nonUtf8 }
  -- An identifier the preprocessor cannot name (`refusedIdent`) is an
  -- error at the operator, before a pragma (`GCC poison`) acts on it.
  for d in ds do
    if refusedIdent d.id then err d.id d.msg (some t)
  let ts := ts.map fun x =>
    { x with sline := t.sline, col := t.col, pfile := t.pfile, pline := t.pline, pcol := t.pcol,
             sys := t.sys, exp := t.exp, site := t.site, enc := Tok.encIf s.nonUtf8 x.enc }
  pragma ts t src

/-- A pragma (the tokens after `pragma`), at the position of `at_`. The
pragmas that GCC's preprocessor carries out are carried out; the others are
written out, with their operands macro-replaced for `redefine_extname` and
`message` (as GCC's preprocessor does). -/
partial def pragma (ts : Array Tok) (at_ : Tok) (src : Tok) : PPM ω Unit := do
  let word (i : Nat) : String := match ts[i]? with
    | some t => if t.kind == .ident then t.text else ""
    | none => ""
  let w0 := word 0
  let w1 := word 1
  let st ← get
  if w0 == "once" then
    if let some f := st.files.back? then
      if f.kind == .main then warn "cpp.pragma-once" "#pragma once in main file" (some at_)
      modify fun st => { st with cold.once := st.once.insert f.key }
    return
  if w0 == "push_macro" || w0 == "pop_macro" then
    match ts[1]?, ts[2]?, ts[3]? with
    | some lp, some s, some rp =>
      if lp.isPunct "(" && s.kind == .string && rp.isPunct ")" then
        let n := stringContents s
        if w0 == "push_macro" then
          let cur := st.macros.get? n
          modify fun st => { st with cold.pushed := st.pushed.insert n ((st.pushed.getD n #[]).push cur) }
        else
          let stack := st.pushed.getD n #[]
          if let some prev := stack.back? then
            modify fun st =>
              let ms := match prev with
                | some m => st.macros.insert n m
                | none => st.macros.erase n
              { st with cold.pushed := st.pushed.insert n stack.pop, cold.macros := ms }
            logMacro n prev
        return
    | _, _, _ => pure ()
    err "cpp.pragma" s!"invalid #pragma {w0} directive" (some at_)
    return
  if w0 == "GCC" then
    if w1 == "system_header" then
      if let some f := st.files.back? then
        if f.kind == .main then
          warn "cpp.pragma-system-header" "#pragma system_header ignored outside include file"
            (some at_)
        else
          modifyFile fun f => { f with sys := true }
      return
    if w1 == "poison" then
      for x in ts.extract 2 ts.size do
        if x.kind != .ident then
          err "cpp.pragma" "invalid #pragma GCC poison directive" (some x)
          break
        if (← get).macros.contains x.name && !(← get).poisoned.contains x.name then
          warn "cpp.poisoned" s!"poisoning existing macro \"{x.text}\"" (some x)
        modify fun st => { st with cold.poisoned := st.poisoned.insert x.name }
      return
    if w1 == "warning" || w1 == "error" then
      let msg := match ts[2]? with
        | some s => if s.kind == .string then stringContents s else spell (ts.extract 2 ts.size)
        | none => ""
      if w1 == "warning" then report .warning "cpp.warning" msg (some at_) (force := true)
      else err "cpp.error" msg (some at_)
      return
    if w1 == "dependency" then
      match ← headerName (ts.extract 2 ts.size) at_ with
      | some (n, q, _) =>
        if (← findInclude "#pragma GCC dependency" n q false).isNone then
          fatal "cpp.include-not-found" s!"{n}: No such file or directory" (some at_)
      | none => err "cpp.pragma" "invalid #pragma GCC dependency directive" (some at_)
      return
  let ts ← if w0 == "redefine_extname" || w0 == "message" then do
      let (es, _) ← expandList (ts.extract 1 ts.size) at_
      pure (#[ts[0]!] ++ es)
    else pure ts
  -- The pragma line is output text.
  if let some b := ts.find? (·.nonUtf8) then reportNonUtf8 b at_.pfile at_.pline at_.pcol
  emitLine ("#pragma " ++ spellPragma ts) at_ (some src)

/-- The value of `__has_embed` for a found resource (C23 6.10.4.1): 1 if it
is not empty, 2 if it is, 0 if a parameter is not supported. -/
partial def embedAvailability (path : String) (params : Array Tok) (at_ : Tok) : PPM ω Nat := do
  let onQuery := (← get).host.onQuery
  let some ps ← embedParams params at_ (check := true) |
    onQuery (.embed at_.text path none false (some 0)); return 0
  let some bytes ← readFileCached path |
    onQuery (.embed at_.text path ps.limit true (some 0)); return 0
  let n := match ps.limit with
    | some l => min l bytes.size
    | none => bytes.size
  let v := if n == 0 then 2 else 1
  onQuery (.embed at_.text path ps.limit true (some v))
  return v

/-- Parse the parameters of `#embed` (C23 6.10.4.2 to 6.10.4.5). With
`check`, an unknown parameter makes the result `none` (for `__has_embed`)
instead of an error. -/
partial def embedParams (ts : Array Tok) (at_ : Tok) (check := false) : PPM ω (Option EmbedParams) := do
  let mut ps : EmbedParams := {}
  let mut seen : Array String := #[]
  let mut i := 0
  while i < ts.size do
    let t := ts[i]!
    if t.kind != .ident then
      if !check then err "cpp.embed" s!"invalid #embed parameter '{t.text}'" (some t)
      return none
    -- The name: `name`, `prefix::name` (with `__x__` spellings).
    let mut name := normaliseAttribute t.text
    let mut j := i + 1
    if (ts[j]?.map (·.isPunct "::")).getD false ||
        ((ts[j]?.map (·.isPunct ":")).getD false && (ts[j+1]?.map (·.isPunct ":")).getD false) then
      let k := if (ts[j]!).isPunct "::" then j + 1 else j + 2
      match ts[k]? with
      | some x =>
        name := normaliseAttribute t.text ++ "::" ++ normaliseAttribute x.text
        j := k + 1
      | none => pure ()
    -- The balanced clause.
    let mut clause : Option (Array Tok) := none
    if (ts[j]?.map (·.isPunct "(")).getD false then
      let mut depth := 0
      let mut k := j + 1
      let mut body := #[]
      let mut closed := false
      while k < ts.size do
        let x := ts[k]!
        if x.isPunct "(" then depth := depth + 1
        else if x.isPunct ")" then
          if depth == 0 then
            closed := true
            break
          depth := depth - 1
        body := body.push x
        k := k + 1
      if !closed then
        if !check then err "cpp.embed" "unbalanced parentheses in #embed parameter" (some t)
        return none
      clause := some body
      j := k + 1
    -- A standard parameter may be given once (C23 6.10.4.1p4).
    if seen.contains name then
      if !check then err "cpp.embed" s!"duplicate #embed parameter '{name}'" (some t)
      return none
    seen := seen.push name
    match name, clause with
    | "limit", some c =>
      let (es, _) ← expandList c at_
      let es := es.map fun x => if x.kind == .ident then mkTok .number "0" x else x
      match evalIf { dialect := (← get).cfg.dialect, target := (← get).cfg.target, sys := at_.sys } es with
      | .ok (v, _) =>
        if v.v < 0 then
          if !check then err "cpp.embed" "negative #embed limit" (some t)
          return none
        ps := { ps with limit := some v.v.toNat }
      | .error (_, _, id, msg) =>
        if !check then err id msg (some t)
        return none
    | "prefix", some c => ps := { ps with pfx := c }
    | "suffix", some c => ps := { ps with sfx := c }
    | "if_empty", some c => ps := { ps with ifEmpty := c }
    | _, _ =>
      if !check then err "cpp.embed" s!"unsupported #embed parameter '{name}'" (some t)
      return none
    i := j
  return some ps

-- Directives.

/-- `directive`, leaving the outermost invocation being read, and where it
ends so far, as they are (`Track.ends`): a directive between the arguments
of an invocation (`#if ON`) expands its own macros, which are no part of it
(#634). Only there, or looking ahead for an invocation's `(`, is one being
read: elsewhere the next invocation starts afresh (`startOuter`). -/
partial def directiveKeepingEnds (ts : Array Tok) (skipping : Bool) : PPM ω Unit := do
  let st ← get
  if !st.cfg.track || (st.inArgs == 0 && st.lookahead == 0) then return ← directive ts skipping
  let es := st.tr.ends
  directive ts skipping
  modify fun st =>
    { st with tr.ends := { st.tr.ends with file := es.file, line := es.line, col := es.col, stop := es.stop } }

/-- Process a directive line (`ts[0]` is `#`). `skipping`: the current group
is skipped, so only conditional directives matter. -/
partial def directive (ts : Array Tok) (skipping : Bool) : PPM ω Unit := do
  let hash := ts[0]!
  modify fun st => { st with cold.directives := st.directives + 1,
                             tr.trackDirs := if st.cfg.track && hash.ofile != 0 then
                               st.trackDirs.push (packDir hash.ofile hash.obeg) else st.trackDirs }
  let some d := ts[1]? | return  -- the null directive
  let st ← get
  let cfg := st.cfg
  -- The multiple-include optimisation sees directives at the outermost
  -- level.
  let depth := (st.files.back?.map (·.conds.size)).getD 0
  if depth == 0 && !skipping then
    let isGuard := d.isIdent "ifndef" && (ts[2]?.map (·.kind == .ident)).getD false
    let g := if isGuard then ts[2]!.name else ""
    modifyFile fun f =>
      let mi := match f.mi with
        | .start => if isGuard then .inGuard g else .invalid
        | _ => .invalid
      { f with mi }
  if d.kind == .number then
    if !skipping then lineDirective ts true
    return
  if d.kind != .ident then
    if !skipping then err "cpp.invalid-directive" s!"invalid preprocessing directive" (some d)
    return
  let rest := ts.extract 2 ts.size
  let c23d := cfg.hasC23Directives
  match d.text with
  | "if" | "ifdef" | "ifndef" =>
    if skipping then pushCond { active := false, taken := true, tok := d }
    else
      let v ← if d.text == "if" then evalCond rest d else ifdefCond rest d
      pushCond { active := v, taken := v, tok := d }
  | "elif" => elifDirective rest d none
  | "elifdef" => if c23d then elifDirective rest d (some true) else
      if !skipping then err "cpp.invalid-directive" "invalid preprocessing directive #elifdef" (some d)
  | "elifndef" => if c23d then elifDirective rest d (some false) else
      if !skipping then err "cpp.invalid-directive" "invalid preprocessing directive #elifndef" (some d)
  | "else" =>
    let some c := (← get).files.back!.conds.back? |
      err "cpp.else-without-if" "#else without #if" (some d)
    if c.sawElse then
      err "cpp.else-after-else" "#else after #else" (some d)
      -- GCC reports the start of the conditional as a second error.
      err "cpp.else-after-else" "the conditional began here" (some c.tok)
    let parentActive := !c.taken || c.active
    if !rest.isEmpty && parentActive && (c.active || !c.taken) then
      warn "cpp.extra-tokens" "extra tokens at end of #else directive" (some rest[0]!)
    setCond { c with active := !c.taken, taken := true, sawElse := true }
  | "endif" =>
    let f := (← get).files.back!
    let some c := f.conds.back? | err "cpp.endif-without-if" "#endif without #if" (some d)
    if !rest.isEmpty && !skipping then
      warn "cpp.extra-tokens" "extra tokens at end of #endif directive" (some rest[0]!)
    modifyFile fun f =>
      let mi := match f.mi with
        | .inGuard g => if f.conds.size == 1 then .closed g else .inGuard g
        | m => m
      { f with conds := f.conds.pop, mi }
    let _ := c
  | _ =>
    if skipping then return
    match d.text with
    | "define" => defineDirective rest d
    | "undef" => undefDirective rest d
    | "include" => includeDirective rest d false false
    | "include_next" => includeDirective rest d true false
    | "import" => includeDirective rest d false true
    | "line" => lineDirective ts false
    | "error" =>
      err "cpp.error" ("#error " ++ spell rest) (some d)
    | "warning" =>
      report .warning "cpp.warning" ("#warning " ++ spell rest) (some d) (force := true)
    | "pragma" =>
      -- The directive's range, from the `#` to its last token.
      let last := ts.back!
      let oend := if last.ofile == hash.ofile && hash.oend ≤ last.oend then last.oend else hash.oend
      pragma rest hash { hash with oend }
    | "ident" | "sccs" =>
      match rest[0]? with
      | some s =>
        if s.kind == .string then
          if s.nonUtf8 then reportNonUtf8 s hash.pfile hash.pline hash.pcol
          emitLine ("#ident " ++ s.text) hash
        else err "cpp.ident" s!"invalid #{d.text} directive" (some d)
      | none => err "cpp.ident" s!"invalid #{d.text} directive" (some d)
    | "embed" =>
      if c23d then embedDirective rest d (ts[0]!.ofile, ts[0]!.obeg, (ts.back?.map (·.oend)).getD d.oend)
      else err "cpp.invalid-directive" "invalid preprocessing directive #embed" (some d)
    | "assert" | "unassert" =>
      err "unsupported.cpp-assert" s!"#{d.text} is not supported" (some d)
    | n => err "cpp.invalid-directive" s!"invalid preprocessing directive #{n}" (some d)

partial def pushCond (c : Cond) : PPM ω Unit :=
  modifyFile fun f => { f with conds := f.conds.push c }

partial def setCond (c : Cond) : PPM ω Unit :=
  modifyFile fun f =>
    -- A guard with an `#else` or `#elif` is not an include guard.
    let mi := match f.mi with
      | .inGuard _ => if f.conds.size == 1 then .invalid else f.mi
      | m => m
    { f with conds := f.conds.pop.push c, mi }

/-- `#elif`, `#elifdef` (`some true`) and `#elifndef` (`some false`). The
condition is not evaluated once a group has been taken. -/
partial def elifDirective (rest : Array Tok) (d : Tok) (defKind : Option Bool) : PPM ω Unit := do
  let some c := (← get).files.back!.conds.back? |
    err "cpp.elif-without-if" s!"#{d.text} without #if" (some d)
  if c.sawElse then
    err "cpp.elif-after-else" s!"#{d.text} after #else" (some d)
    err "cpp.elif-after-else" "the conditional began here" (some c.tok)
  if c.taken then
    setCond { c with active := false }
    return
  let v ← match defKind with
    | none => evalCond rest d
    -- `ifdefCond` negates for `#elifndef` itself.
    | some _ => ifdefCond rest d
  setCond { c with active := v, taken := v }

/-- `#ifdef`/`#ifndef` (and `#elifdef`/`#elifndef`): whether the name is
defined (negated for the `n` forms). -/
partial def ifdefCond (rest : Array Tok) (d : Tok) : PPM ω Bool := do
  let some n := rest[0]? |
    err "cpp.missing-name" s!"no macro name given in #{d.text} directive" (some d); return false
  if n.kind != .ident then
    err "cpp.missing-name" s!"macro names must be identifiers" (some n)
    return false
  if rest.size > 1 then
    warn "cpp.extra-tokens" s!"extra tokens at end of #{d.text} directive" (some rest[1]!)
  let v ← definedForIf n.name
  return if d.text == "ifndef" || d.text == "elifndef" then !v else v

/-- Evaluate a `#if` or `#elif` condition. -/
partial def evalCond (rest : Array Tok) (d : Tok) : PPM ω Bool := do
  modify fun st => { st with inIf := true, ifEnds := #[], ifAts := #[] }
  let r ← try
      let (es, _) ← keepingPragma (expandList rest d (ifAts := true))
      pure es
    finally
      modify fun st => { st with inIf := false }
  -- A condition with a token that is not UTF-8 is not evaluated: its value
  -- would not be GCC's (`'\xE9'`).
  if let some b := r.find? (·.nonUtf8) then
    refuseNonUtf8 b
    return false
  let st ← get
  -- A diagnostic about a character constant's value (`IfDiag`) from a
  -- macro invocation is where the outermost invocation ends as far as it
  -- is read when the constant is produced: the latest closing `)` then
  -- (`St.ifAts`; `#define H(x) x + ID` and `H('ab')(1)`: that of `H`,
  -- #642), or the macro name of an object-like macro, in the directive's
  -- file, with the macros' notes, as GCC 14 places it; one spelled in the
  -- directive outside every invocation is at the constant, the place
  -- GCC 14 gives (#628).
  let at_ (i : Nat) (value : Bool) (dflt : Tok) : Tok :=
    let t := r[i]?.getD dflt
    if !value || t.exp == 0 then t else
    let (line, col) := ((st.ifAts[i]?).getD none).getD (t.pline, t.pcol)
    { t with sfile := t.pfile, sline := line, col, sys := d.sys, text := "" }
  match evalIf { dialect := st.cfg.dialect, target := st.cfg.target, sys := d.sys } r with
  | .ok (v, ws) =>
    for (i, value, id, msg) in ws do
      warn id msg (some (at_ i value d))
    return v.v != 0
  | .error (i, value, id, msg) =>
    let msg := if rest.isEmpty then s!"#{d.text} with no expression" else msg
    err id msg (some (at_ i value (r.back?.getD d)))
    return false

/-- `#line` (C11 6.10.4) and the line markers `# N "file" flags` that GCC
accepts in source. -/
partial def lineDirective (ts : Array Tok) (marker : Bool) : PPM ω Unit := do
  let d := ts[1]!
  -- The operands are macro-replaced (C11 6.10.4p5), all of them, even when
  -- the first is already a number. GCC replaces a line marker's file name
  -- too, but not its flags (#538: `# 40 "v.h" M` is an invalid flag, even
  -- with `M` defined as 3), and its number is a number already. The file
  -- name is the first token of the replacement of the tokens after the
  -- number, which reads a function-like macro's invocation whole (#557:
  -- `# 42 SRC() 1`); the rest of that replacement is dropped, and the
  -- flags are the tokens after what it read, as GCC does.
  let rest ← if marker then do
      let (name, flags) ← keepingPragma (expandFirst (ts.extract 2 ts.size) d)
      pure (#[ts[1]!] ++ name.toArray ++ flags)
    else (·.1) <$> keepingPragma (expandList (ts.extract 2 ts.size) d)
  -- As GCC, an operand from a macro's replacement is reported at the
  -- macro name, in the directive's file.
  let atUse (t : Tok) : Tok := if t.exp == 0 then t else
    { t with sfile := t.pfile, sline := t.pline, col := t.pcol, exp := 0, sys := d.sys, text := "" }
  let some n := rest[0]? |
    err "cpp.line" "unexpected end of #line directive" (some d); return
  if n.kind != .number || !n.text.all Char.isDigit then
    err "cpp.line" s!"\"{n.text}\" after #line is not a positive integer" (some (atUse n))
    return
  let v := n.text.toNat!
  if v > 2147483647 then warn "cpp.line" "line number out of range" (some n)
  let mut fname : Option String := none
  let mut fbytes : Option ByteArray := none
  let mut sys : Option Bool := none
  -- A line marker's flag 1 (true) or 2 (false), with its token.
  let mut enters : Option (Bool × Tok) := none
  if let some s := rest[1]? then
    if s.kind == .string && s.text.startsWith "\"" then
      -- Only a token marked as not UTF-8 spells its bytes with the
      -- private-use characters of `Str.encodeNonUtf8`; in any other, such a
      -- character is itself.
      let body := stringContents s
      let (bytes, probs) := unescapeFileName
        (if s.nonUtf8 then Str.decodeNonUtf8 body else body.toUTF8)
        (iso := !(← get).cfg.dialect.gnu && !d.sys)
      -- As GCC, at the operand where the directive uses it (the macro name
      -- for a name from a macro), in the directive's file.
      let at_ := if s.exp == 0 then s else
        { s with sfile := s.pfile, sline := s.pline, col := s.pcol, exp := 0, sys := d.sys,
                 text := "" }
      for (isErr, id, msg) in probs do
        if isErr then err id msg (some at_) else warn id msg (some at_)
      -- The name is output text, in the line marker below: as the external
      -- preprocessor's output is checked, at the marker's line. Its bytes
      -- are those of the decoded name, which an escape (`"\xE9.c"`) can
      -- make not UTF-8, and which ends at a NUL byte, as the host's does.
      if (Str.firstNonUtf8 bytes 0 bytes.size).isSome then
        let w := (← get).w
        reportNonUtf8 s w.curFile (if w.atBol then w.curLine else w.curLine + 1) d.pcol
          (some bytes)
      fname := some (bytesToString bytes)
      fbytes := some bytes
      if marker then
        -- The flags, as GCC reads them: 1 or 2, then 3, then 4 (only after
        -- 3), each at most once. Any other token where a flag can be is an
        -- error (and any token after it a warning), after a 4 a warning;
        -- the marker still takes effect, with the flags before it (#538).
        let mut i := 2
        if let some t := rest[i]? then
          if t.text == "1" || t.text == "2" then
            enters := some (t.text == "1", t); i := i + 1
        let mut s3 := false
        let mut f4 := false
        if (rest[i]?.map (·.text)) == some "3" then
          s3 := true; i := i + 1
          if (rest[i]?.map (·.text)) == some "4" then f4 := true; i := i + 1
        if let some t := rest[i]? then
          if f4 then warn "cpp.extra-tokens" "extra tokens at end of line marker" (some t)
          else
            err "cpp.line" s!"invalid flag \"{t.text}\" in line directive" (some t)
            if let some t' := rest[i + 1]? then
              warn "cpp.extra-tokens" "extra tokens at end of line marker" (some t')
        sys := some s3
      else if rest.size > 2 then
        warn "cpp.extra-tokens" "extra tokens at end of #line directive" (some rest[2]!)
    else
      err "cpp.line" s!"invalid filename \"{s.text}\"" (some (atUse s))
      return
  let fid? ← match fname, fbytes with
    | some f, some bytes =>
      if (Str.firstNonUtf8 bytes 0 bytes.size).isSome then
        -- A name that is not UTF-8 is known by its bytes, not by its lossy
        -- spelling (`"\xE9.c"` and `"\uFFFD.c"` are different files): its
        -- key starts with a NUL, which no name has.
        let raw := Str.encodeNonUtf8 bytes 0 bytes.size
        let fid ← internNameAs ("\x00" ++ raw) f
        modify fun st => { st with cold.nonUtf8Names := st.cold.nonUtf8Names.insert fid raw }
        pure (some fid)
      else some <$> internName f
    | some f, none => some <$> internName f
    | none, _ => pure none
  -- An empty file name, in a line marker with flag 1, is `<stdin>`, and
  -- with flag 2 names the presumed includer, whichever it is (GCC 14 and
  -- 15); without a flag it is the empty name.
  let fid? ← if !marker || fname != some "" then pure fid? else
    match enters with
    | some (true, _) => some <$> internName "<stdin>"
    | some (false, _) => pure (((← get).includers.back?.map (·.fid)).orElse fun _ => fid?)
    | none => pure fid?
  -- Flag 1 enters a presumed file included from the line after the marker
  -- or, when the marker is the file's last logical line, from the line the
  -- end of the file goes on at (`returnLine`, #568); flag 2 returns to the
  -- presumed includer, and is ignored, as GCC does, unless it names that
  -- includer's file (#538: GCC goes on in the file it was in, a system
  -- header's warning aside).
  if let some (enter, ft) := enters then
    let st ← get
    let f := st.files.back!
    if enter then
      let i : Includer := { fid := f.fid, sys := f.sys,
                            line := (Int.ofNat (returnLine f true) + f.delta).toNat }
      pushIncluder i
    else if (st.includers.back?.map (·.fid)) == fid? then
      modify fun st => { st with cold.includers := st.includers.pop }
      -- Returning to `<command-line>`, a `-include` file's includer, GCC
      -- goes on at the main file's first line, outside a system header.
      if (st.includers.back?.map (·.cmdLine)) == some true then
        let main := (st.files[0]?.map (·.fid)).getD f.fid
        modifyFile fun f => { f with delta := 1 - Int.ofNat f.lp.line, fid := main, sys := false,
                                     mapLine := f.lp.line }
        modify fun st =>
          let f := st.files.back!
          { st with w := (st.w.marker st.names (fid?.getD f.fid) v (sys.getD false) "2").marker
                           st.names f.fid 1 false }
        checkOutput (some d)
        return
    else
      warn "cpp.line"
        s!"file \"{fname.getD ""}\" linemarker ignored due to incorrect nesting" (some ft)
      return
  modifyFile fun f =>
    { f with delta := Int.ofNat v - Int.ofNat f.lp.line, fid := fid?.getD f.fid,
             sys := sys.getD f.sys, mapLine := f.lp.line }
  -- As GCC does, every `#line` directive and line marker gives a line
  -- marker in the output, even one that sets the line the text is already
  -- on (so a token after `#line N` never joins the line before it); with
  -- the marker's flag 1 or 2, as GCC writes it.
  let flag := match enters with
    | some (true, _) => "1"
    | some (false, _) => "2"
    | none => ""
  modify fun st =>
    let f := st.files.back!
    { st with w := st.w.marker st.names f.fid v f.sys flag }
  checkOutput (some d)

partial def undefDirective (rest : Array Tok) (d : Tok) : PPM ω Unit := do
  let some n := rest[0]? | err "cpp.missing-name" "no macro name given in #undef directive" (some d)
  if n.kind != .ident then err "cpp.missing-name" "macro names must be identifiers" (some n); return
  if n.text == "defined" then
    err "cpp.bad-macro-name" "\"defined\" cannot be used as a macro name" (some n); return
  if rest.size > 1 then warn "cpp.extra-tokens" "extra tokens at end of #undef directive" (some rest[1]!)
  if let some m := (← get).macros.get? n.name then
    if m.builtin != .none then warn "cpp.undef-builtin" s!"undefining \"{n.text}\"" (some n)
  modify fun st => { st with cold.macros := st.macros.erase n.name }
  logMacro n.name none

/-- `#define` (C11 6.10.3). -/
partial def defineDirective (rest : Array Tok) (d : Tok) : PPM ω Unit := do
  let some n := rest[0]? | err "cpp.missing-name" "no macro name given in #define directive" (some d)
  if n.kind != .ident then err "cpp.missing-name" "macro names must be identifiers" (some n); return
  if n.text == "defined" || ((← get).cfg.c23 && (n.text == "__has_c_attribute" ||
      n.text == "__has_include" || n.text == "__has_embed")) then
    err "cpp.bad-macro-name" s!"\"{n.text}\" cannot be used as a macro name" (some n); return
  let mut i := 1
  let mut fnLike := false
  let mut params : Array String := #[]
  let mut variadic := false
  if (rest[1]?.map fun t => t.isPunct "(" && !t.ws).getD false then
    fnLike := true
    i := 2
    let mut expectParam := true
    let mut closed := false
    while i < rest.size do
      let t := rest[i]!
      i := i + 1
      if t.isPunct ")" then
        if expectParam && !params.isEmpty then
          err "cpp.macro-params" "expected parameter name before ')'" (some t); return
        closed := true
        break
      if !expectParam then
        if t.isPunct "," then expectParam := true; continue
        err "cpp.macro-params" s!"expected ',' or ')' in macro parameter list, found '{t.text}'" (some t)
        return
      if t.isPunct "..." then
        variadic := true
        params := params.push "__VA_ARGS__"
        expectParam := false
        if !((rest[i]?.map (·.isPunct ")")).getD false) then
          err "cpp.macro-params" "missing ')' after \"...\"" (some t); return
        continue
      if t.kind != .ident then
        err "cpp.macro-params" s!"expected parameter name, found '{t.text}'" (some t); return
      if t.text == "__VA_ARGS__" then
        err "cpp.macro-params" "__VA_ARGS__ can not be used as a parameter name" (some t); return
      if params.contains t.name then
        err "cpp.macro-params" s!"duplicate macro parameter \"{t.text}\"" (some t); return
      params := params.push t.name
      expectParam := false
      -- GNU named variable arguments: `name...`.
      if (rest[i]?.map (·.isPunct "...")).getD false then
        variadic := true
        i := i + 1
        if !((rest[i]?.map (·.isPunct ")")).getD false) then
          err "cpp.macro-params" "missing ')' after \"...\"" (some t); return
    if !closed then err "cpp.macro-params" "missing ')' in macro parameter list" (some n); return
  else if let some t := rest[1]? then
    if !t.ws then
      -- C11 6.10.3p3 requires white space after the name of an object-like
      -- macro; GCC warns, whatever the token (`#define A+`, `#define B"x"`).
      warn "cpp.missing-whitespace" "missing whitespace after the macro name" (some t)
  let body := rest.extract i rest.size
  let body := body.modify 0 fun t => { t with ws := false }
  let some items ← compileBody body params variadic fnLike | return
  let m : Macro := { name := n.name, fnLike, params, variadic, body, items,
                     hasPaste := body.any (·.isHashHash), file := n.sfile, line := n.sline,
                     col := n.col }
  let st ← get
  if let some old := st.macros.get? n.name then
    if old.builtin != .none then
      warn "cpp.builtin-redefined" s!"redefining builtin macro \"{n.text}\"" (some n)
    else if !sameDefinition old m then
      let p : SrcPos := { file := st.names[old.file]?.getD "", line := old.line, col := old.col }
      if !n.sys then
        let dg : Diagnostic :=
          { id := "cpp.macro-redefined", severity := .warning, range := some (tokRange st n),
            message := s!"\"{n.text}\" redefined",
            notes := [{ range := some ⟨p, p⟩, message := "this is the location of the previous definition" }] }
        modify fun st => { st with cold.diags := st.diags.push dg }
  modify fun st => { st with cold.macros := st.macros.insert n.name m }
  logMacro n.name (some m)

/-- C11 6.10.3p2: two definitions are the same if their parameters and
replacement lists are identical, white space separations included. -/
partial def sameDefinition (a b : Macro) : Bool :=
  a.fnLike == b.fnLike && a.params == b.params && a.variadic == b.variadic &&
  a.body.size == b.body.size &&
  (List.range a.body.size).all fun i =>
    let x := a.body[i]!
    let y := b.body[i]!
    x.kind == y.kind && x.text == y.text && (i == 0 || x.ws == y.ws)

/-- Compile a replacement list: find the parameters, `#`, `##` and
`__VA_OPT__`, and check the constraints of C11 6.10.3.2p1 and 6.10.3.3p1. -/
partial def compileBody (body : Array Tok) (params : Array String) (variadic fnLike : Bool) :
    PPM ω (Option (Array BItem)) := do
  let st ← get
  let paramIdx (t : Tok) : Option Nat :=
    if t.kind != .ident then none else params.findIdx? (· == t.name)
  let mut items : Array BItem := #[]
  let mut i := 0
  while i < body.size do
    let t := body[i]!
    if t.isHashHash then
      if i == 0 || i + 1 == body.size then
        err "cpp.paste-position" "'##' cannot appear at either end of a macro expansion" (some t)
        return none
      items := items.push (.paste t)
      i := i + 1
      continue
    if t.kind == .ident && t.text == "__VA_ARGS__" && !variadic then
      warn "cpp.va-args" "__VA_ARGS__ can only appear in the expansion of a variadic macro" (some t)
    if fnLike && variadic && t.isIdent "__VA_OPT__" then
      let some (inner, j) ← vaOpt body (i + 1) t | return none
      let some its ← compileBody inner params variadic fnLike | return none
      -- Its range is that of `__VA_OPT__ ( ... )`, for an operand of `##`.
      items := items.push (.vaopt its (spanOf t t body[j-1]!) false)
      i := j
      continue
    if fnLike && t.isHash then
      match body[i+1]? with
      | some p =>
        if let some k := paramIdx p then
          -- The operator's range is that of `# x`, for the stringised token.
          items := items.push (.str k (spanOf t t p))
          i := i + 2
          continue
        if variadic && p.isIdent "__VA_OPT__" then
          let some (inner, j) ← vaOpt body (i + 2) p | return none
          let some its ← compileBody inner params variadic fnLike | return none
          items := items.push (.strVaopt its (spanOf t t body[j-1]!))
          i := j
          continue
      | none => pure ()
      err "cpp.stringify" "'#' is not followed by a macro parameter" (some t)
      return none
    match paramIdx t with
    | some k => items := items.push (.param k t false)
    | none => items := items.push (.tok t)
    i := i + 1
  -- Operands of `##` take their arguments without macro replacement.
  let isPaste (j : Nat) : Bool := match items[j]? with
    | some (.paste _) => true
    | _ => false
  -- The range of each `##` is that of its operands, or for one that
  -- continues a chain (`x ## y ## z`), from the first operand of the chain:
  -- the range of the pasted token.
  for j in [1:items.size - 1] do
    if let .paste t := items[j]! then
      let left := match items[j-2]? with
        | some (.paste p) => if j ≥ 2 then p else itemTok items[j-1]!
        | _ => itemTok items[j-1]!
      items := items.set! j (.paste (spanOf left t (itemTok items[j+1]!)))
  let compiled := items.mapIdx fun j it =>
    let raw := (j > 0 && isPaste (j - 1)) || isPaste (j + 1)
    match it with
    | .param k t _ => .param k t raw
    | .vaopt its t _ => .vaopt its t raw
    | x => x
  let _ := st
  return some compiled
where
  /-- The token that gives an item's range. -/
  itemTok : BItem → Tok
    | .tok t | .param _ t _ | .str _ t | .paste t | .vaopt _ t _ | .strVaopt _ t => t
  /-- `op` with the spelling range from `a` to `b`, when they are spelled in
  its file in order. -/
  spanOf (a op b : Tok) : Tok :=
    if a.ofile == op.ofile && b.ofile == op.ofile && a.obeg ≤ op.obeg && op.oend ≤ b.oend then
      { op with obeg := a.obeg, oend := b.oend }
    else op
  /-- The parenthesised content after `__VA_OPT__`. -/
  vaOpt (body : Array Tok) (j : Nat) (t : Tok) : PPM ω (Option (Array Tok × Nat)) := do
    if !((body[j]?.map (·.isPunct "(")).getD false) then
      err "cpp.va-opt" "__VA_OPT__ must be followed by an open parenthesis" (some t)
      return none
    let mut depth := 0
    let mut k := j + 1
    while k < body.size do
      let x := body[k]!
      if x.isPunct "(" then depth := depth + 1
      else if x.isPunct ")" then
        if depth == 0 then return some (body.extract (j + 1) k, k + 1)
        depth := depth - 1
      else if x.isIdent "__VA_OPT__" then
        err "cpp.va-opt" "__VA_OPT__ may not appear in a __VA_OPT__ operand" (some x)
        return none
      k := k + 1
    err "cpp.va-opt" "unterminated __VA_OPT__" (some t)
    return none

/-- `#include`, `#include_next` and `#import`. -/
partial def includeDirective (rest : Array Tok) (d : Tok) (next once : Bool) : PPM ω Unit := do
  let some (name, quoted, extra) ← headerName rest d |
    err "cpp.include-syntax" s!"#{d.text} expects \"FILENAME\" or <FILENAME>" (some d)
  if name.isEmpty then err "cpp.include-syntax" s!"empty filename in #{d.text}" (some d); return
  if !extra.isEmpty then
    warn "cpp.extra-tokens" s!"extra tokens at end of #{d.text} directive" (some extra[0]!)
  let st ← get
  -- In the main file, `#include_next` is `#include` (with GCC's warning).
  let inMain := (st.files.back?.map (·.kind == .main)).getD false
  if next && inMain then
    warn "cpp.include-next-main" "#include_next in primary source file" (some d)
  let next := next && !inMain
  let some (path, idx, sys) ← findInclude ("#" ++ d.text) name quoted next |
    fatal "cpp.include-not-found" s!"{name}: No such file or directory" (some (rest[0]?.getD d))
  if st.files.size > st.cfg.limits.maxIncludeDepth then
    err "cpp.include-depth" s!"#include nested depth {st.files.size} exceeds maximum of {st.cfg.limits.maxIncludeDepth}" (some d)
    return
  let key ← realKey path
  let st ← get
  if st.once.contains key then skippedInclude; return
  -- The frontend's features header: the queries are answered already.
  if !st.cfg.featuresKey.isEmpty && key == st.cfg.featuresKey then skippedInclude; return
  if let some g := st.guards.get? key then
    if st.macros.contains g then skippedInclude; return
  if once then modify fun st => { st with cold.once := st.once.insert key }
  let some bytes ← readFileCached path |
    fatal "cpp.include-not-found" s!"{name}: cannot read the file" (some d)
  pushFile path key bytes sys idx .include

/-- An `#include` that enters no file: `#pragma once`, `#import` or an
include guard skips it, or it names the frontend's features header (#571).
The file goes on as at the end of a file it included (`popFile`), from the
line `returnLine` gives, so that when the directive is the file's last
logical line and a line marker with flag 2 returned past the includer, the
end of the file goes on there, as GCC 14 and 15 count it: 76, not 75, for
such an `#include` after `# 75 "main.c" 2`, with or without a final
new-line. The chain of presumed includers is unchanged (an empty file,
which is entered and left, can change it). -/
partial def skippedInclude : PPM ω Unit :=
  modifyFile fun f => { f with mapLine := f.lp.line,
                               delta := f.delta + Int.ofNat (returnLine f false) - Int.ofNat f.lp.line }

partial def pushFile (path key : String) (bytes : ByteArray) (sys : Bool) (idx : Option Nat)
    (kind : FileKind) (includer : Option Includer := none) : PPM ω Unit := do
  -- The presumed name: one of the frontend's own headers is presumed to be
  -- in `Config.frontendName`, not where it is cached (#290).
  let cfg := (← get).cfg
  let dir := cfg.frontendDir
  let pre := if dir.endsWith "/" then dir else dir ++ "/"
  let shown := if dir.isEmpty || cfg.frontendName.isEmpty || dir == cfg.frontendName ||
      !path.startsWith pre then path
    else joinPath cfg.frontendName (path.drop pre.length).toString
  let fid ← internName shown
  let ofid ← internName path
  let src := Src.ofBytes bytes (← get).cfg.trigraphs
  let inst := (← get).nextInst
  -- The file's bytes, keyed by the path the host read them from (the
  -- main file's buffer is apart, `runCore`).
  let st ← get
  let (source, st) := if !st.cfg.track then (0, st) else
    match st.trackSourceIds.get? path with
    | some i => (i, st)
    | none =>
      let i := st.trackSources.size
      (i, { st with tr.trackSources := st.trackSources.push (path, some bytes),
                    tr.trackSourceIds := st.trackSourceIds.insert path i })
  set st
  let f : FileState := { src, lp := { pos := 0, line := 1 }, fid, ofid, path, key, sys,
                         dirIdx := idx, kind, source, inst }
  -- The includer, in the chain of presumed includers (`Includer`): that
  -- of a `-include` file is given (`<command-line>`).
  if let some i := includer then
    pushIncluder i
  else if let some g := st.files.back? then
    let i : Includer := { fid := g.fid, sys := g.sys,
                          line := (Int.ofNat (returnLine g false) + g.delta).toNat }
    pushIncluder i
  modify fun st => { st with files := st.files.push f, line := #[], lineIdx := 0,
                             w := st.w.enter st.names fid sys, tr.nextInst := inst + 1,
                             tr.trackIncls := if st.cfg.track then
                               st.trackIncls.push (st.trackOuts.size, ofid + 1, inst) else st.trackIncls }
  checkOutput none

/-- `#embed` (C23 6.10.4): the bytes of the resource as a comma-separated
list of integer constants, with the `prefix` and `suffix` tokens, or the
`if_empty` tokens for an empty resource. The tokens are at the position of
the directive. -/
partial def embedDirective (rest : Array Tok) (d : Tok) (range : Nat × Nat × Nat) : PPM ω Unit := do
  let some (name, quoted, params) ← headerName rest d |
    err "cpp.embed" "#embed expects \"FILENAME\" or <FILENAME>" (some d)
  let some ps ← embedParams params d | return
  let some (path, _, _) ← findInclude "#embed" name quoted false |
    fatal "cpp.embed-not-found" s!"{name}: No such file or directory" (some d)
  let onQuery := (← get).host.onQuery
  let some bytes ← readFileCached path |
    onQuery (.embed "#embed" path ps.limit true none)
    fatal "cpp.embed-not-found" s!"{name}: cannot read the file" (some d)
  let n := match ps.limit with
    | some l => min l bytes.size
    | none => bytes.size
  onQuery (.embed "#embed" path ps.limit true (some n))
  let at_ := { d with ws := true }
  let place (t : Tok) : Tok :=
    { t with pfile := d.pfile, pline := d.pline, pcol := d.pcol, sys := d.sys, site := d.site }
  let mut out : Array Tok := #[]
  if n == 0 then
    out := ps.ifEmpty.map place
  else
    out := ps.pfx.map place
    addWork (2 * n) d
    for i in [0:n] do
      if i > 0 then out := out.push { (mkTok .punct "," { at_ with ws := false }) with origin := .embedded }
      out := out.push { (mkTok .number (toString (bytes[i]!).toNat) { at_ with ws := i == 0 }) with origin := .embedded }
    out := out ++ ps.sfx.map place
  -- The tokens are read (and macro-replaced) as if they were in the
  -- source.
  if !out.isEmpty then
    modify fun st => { st with ctxs := st.ctxs.push { toks := out, embed := st.cfg.track },
                               embedAt := if st.cfg.track then some range else st.embedAt }

end

end LeanCFrontend.InternalCpp
