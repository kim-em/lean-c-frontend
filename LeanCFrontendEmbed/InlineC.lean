/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendEmbed.IncludeC

/-!
# `inline_c`

`inline_c ⸨c| … ⸩ using "m.json"` (or `inline_c r#"…"# using "m.json"`,
any string literal) is `include_c` with the C source in the Lean file
(#220): it elaborates the bytes between the delimiters, an inline unit, in
the pinned environment of the manifest `m.json` (relative to the
directory of the Lean file), against its expected record, and gives the
same kind of literal, an `Embed.Included`. See `docs/INTERFACE.md`,
*Embedding C in Lean*, *`inline_c`*.

* The unit's logical name is the file `S.D.c` in the logical directory of
  the Lean file `S.lean`, which must be in a root of the manifest (the
  first, in manifest order, that contains its real directory; a package
  root stays inside the manifest's directory, so such a manifest is at the
  package's root, with a root `Consumer` for the directory `Consumer` of
  the Lean files), with `D` the declaration's name
  (`Consumer/T.unit.c` for `def unit` in `Consumer/T.lean`), or
  `lineN`, the line of
  `inline_c`, outside a named declaration. So a quoted include searches
  the Lean file's directory first, through the pinned host, recorded as
  every other lookup; `__FILE__` and source locations are that logical
  name, whatever the checkout's path.
* Its expected record is `M.records/L.json` for the logical name `L`,
  written only by `lean-cfront-embed update-inline FILE.lean`, which
  elaborates the Lean file with the variable `reportVar` naming it, so
  that each unit reports its record in an error, and writes the records
  reported: the elaborator itself writes nothing. The record has no read
  of the unit (its bytes are in the Lean file, which Lake tracks), only
  what it observes of the disk.
* A C diagnostic in the unit is reported at its place in the Lean file
  when the literal's text is the source as written (`⸨c| … ⸩`, a raw
  string literal, or a string literal without escapes), and at the
  literal otherwise.
-/

namespace LeanCFrontend.Embed

open Lean Elab Term Parser

/-! ## The delimiter `⸨c| … ⸩` -/

/-- The opening delimiter of an inline C block. -/
def cBlockOpen : String := "⸨c|"
/-- Its closing delimiter. -/
def cBlockClose : Char := '⸩'

/-- `⸨c|`, every character up to the first `⸩` (which the block cannot
contain), and `⸩`, as one atom of the node `cBlock`, with no escapes. -/
def cBlockFn : ParserFn := fun c s =>
  let start := s.pos
  let rec opening (i : String.Pos.Raw) : List Char → Option String.Pos.Raw
    | [] => some i
    | ch :: r => if !c.atEnd i && c.get i == ch then opening (c.next i) r else none
  match opening start cBlockOpen.toList with
  | none => s.mkErrorAt s!"'{cBlockOpen}'" start
  | some i =>
    let rec body (i : String.Pos.Raw) (fuel : Nat) : Option String.Pos.Raw :=
      match fuel with
      | 0 => none
      | fuel + 1 =>
        if c.atEnd i then none
        else if c.get i == cBlockClose then some (c.next i)
        else body (c.next i) fuel
    match body i c.inputString.utf8ByteSize with
    | none => s.mkUnexpectedErrorAt s!"an inline C block that is not closed by '{cBlockClose}'" start
    | some e => mkNodeToken `cBlock start true c (s.setPos e)

def cBlockNoAntiquot : Parser where
  fn := cBlockFn
  info := mkAtomicInfo "cBlock"

@[combinator_formatter cBlockNoAntiquot]
def cBlockNoAntiquot.formatter : PrettyPrinter.Formatter := PrettyPrinter.Formatter.visitAtom `cBlock
@[combinator_parenthesizer cBlockNoAntiquot]
def cBlockNoAntiquot.parenthesizer : PrettyPrinter.Parenthesizer := PrettyPrinter.Parenthesizer.visitToken

/-- An inline C block, `⸨c| … ⸩`. -/
@[run_parser_attribute_hooks] def cBlock : Parser :=
  withAntiquot (mkAntiquot "cBlock" `cBlock) cBlockNoAntiquot

/-- The source of `inline_c`'s literal `s` (a `cBlock` or a string
literal), with the offset in the literal's text of its first byte when the
text has the source as written. -/
def inlineSource? (s : Syntax) : Option (String × Option Nat) :=
  let exact (atom v : String) (k : Nat) : Option Nat :=
    if atom.toUTF8.extract k (k + v.utf8ByteSize) == v.toUTF8 then some k else none
  if s.getKind == `cBlock then
    let a := s[0].getAtomVal
    let b := a.toUTF8
    let k := cBlockOpen.utf8ByteSize
    let v := String.fromUTF8? (b.extract k (b.size - cBlockClose.utf8Size))
    v.map fun v => (v, some k)
  else match s.isStrLit? with
    | none => none
    | some v =>
      let a := s[0].getAtomVal
      -- `r#"`: the `r`, the hashes and the quote.
      let k := if a.startsWith "r" then (a.toList.drop 1).takeWhile (· == '#') |>.length |> (· + 2) else 1
      some (v, exact a v k)

/-! ## Elaboration -/

/-- The environment variable that names the Lean file whose inline units
`update-inline` reports the records of: when it is the real path of the
Lean file, each `inline_c` there runs every check against its own record
instead of the expected one, and then fails with the error
`reportMarker`, which carries the record and where it goes. So the
elaborator never writes a record, and never succeeds without the
expected one: a `lake build` with the variable set fails, writing nothing;
only `update-inline` writes what it reports. -/
def reportVar : String := "CFRONTEND_INLINE_REPORT"

/-- The start of the error that reports a record: then the record's path,
a newline and its text (`Pinned.Record.render`). -/
def reportMarker : String := "inline_c: the record for update-inline, not elaborated: "

/-- The logical name of the inline unit `unit` (`D` above) of the Lean
file `leanFile`, in the pinned environment `l`. -/
def inlineName (l : Pinned.Loaded) (leanFile unit : String) : IO (Except String String) := do
  let real ← try pure (← IO.FS.realPath leanFile).toString
    catch e => return .error s!"cannot resolve the Lean file '{leanFile}': {e}"
  let base := (System.FilePath.mk real).fileStem.getD "unit"
  let some dir := l.logicalOf (Pinned.dirName real) |
    return .error s!"the directory of the Lean file ('{Pinned.dirName real}') is in no root of \
      the manifest {l.path}, so its inline units have no logical name: add a root that contains \
      it (a package root, such as {"{"}\"name\":\"Lib\",\"package\":\"Lib\",\"search\":false} \
      in a manifest at the package's root for the directory Lib of the Lean files)"
  return .ok s!"{dir}/{base}.{unit}.c"

/-- What `inlineIO` fails with: an error before elaboration, or the
diagnostics of `Pinned.checkRun`. -/
inductive InlineError where
  | text (msg : String)
  /-- The diagnostics, of the unit with the logical name `file`. -/
  | diagnostics (file : String) (ds : Array Diagnostic)

/-- Elaborate the inline unit `source`, named `unit`, of the Lean file
`leanFile` with the manifest `man` (as written after `using`, relative to
the Lean file's directory) against its expected record, or, with `report`,
against the record of the run itself (every other check is made): the
value, and with `report` the record's path and text. -/
def inlineIO (leanFile man unit : String) (source : ByteArray) (report : Bool) :
    IO (Except InlineError (Included × Option (String × String))) := do
  let manifest := (System.FilePath.mk (Pinned.dirName leanFile) / man).toString
  let l ← match ← Pinned.load manifest (some (← sysroot)) with
    | .ok l => pure l
    | .error e => return .error (.text e)
  let manifestPath ← match ← manifestLocator leanFile manifest with
    | .ok p => pure p
    | .error e => return .error (.text e)
  let file ← match ← inlineName l leanFile unit with
    | .ok f => pure f
    | .error e => return .error (.text e)
  let r ← match ← Pinned.runInline l file source with
    | .ok r => pure r
    | .error e => return .error (.diagnostics file #[Pinned.diag "pinned.path" e])
  let recPath := Pinned.recordPath l.path file
  let expected ← if report then pure (.ok (some r.record)) else Pinned.readExpected l file
  let expected ← match expected with
    | .ok e => pure e
    | .error e => return .error (.text e)
  match ← Pinned.checkRun r recPath s!"`lake exe lean-cfront-embed update-inline {leanFile}`" expected with
  | .error ds => return .error (.diagnostics file ds)
  | .ok (e, r) =>
    return .ok ({ elaborated := e, record := r.record, manifestPath, source := r.source },
      if report then some (recPath, r.record.render) else none)

/-- The names of the inline units already elaborated in this file, which
must differ (so must their logical names and their records). -/
initialize inlineUnitsExt : EnvExtension (Std.HashSet String) ← registerEnvExtension (pure {})

/-- The name `D` of the inline unit at `stx`: the declaration's, or
`lineN`. -/
def unitName (stx : Syntax) : TermElabM String := do
  let line := s!"line{(← getFileMap).toPosition (stx.getPos?.getD 0) |>.line}"
  match ← getDeclName? with
  | none => return line
  | some n =>
    let n := privateToUserName n.eraseMacroScopes
    if n.isAnonymous || n.isInternal then return line
    let s := n.toString (escape := false)
    if s.contains '/' || s.contains '\\' then
      throwErrorAt stx "inline_c: the declaration's name '{s}' cannot be part of a file name"
    return s

/-- The Lean range of the C range `r` of the inline unit `file`, whose
source `src` starts at byte `base` of the Lean file. -/
def mapRange (file : String) (src : ByteArray) (base : Nat) (r : SrcRange) : Option Syntax := do
  guard (r.start.file == file && r.stop.file == file && r.start.line > 0)
  -- The byte offset of the start of each line.
  let starts := Id.run do
    let mut out := #[0]
    for h : i in [0:src.size] do
      if src[i] == 10 then out := out.push (i + 1)
    return out
  let at? (p : SrcPos) : Option Nat := do
    let s ← starts[p.line - 1]?
    let e := (starts[p.line]?.map (· - 1)).getD src.size
    return min e (s + (p.col - 1))
  let a ← at? r.start
  let b ← at? r.stop
  -- Past the last character of the range, to the next character boundary.
  let b := Id.run do
    let mut b := min src.size (max a b + 1)
    while b < src.size && src[b]! &&& 0xC0 == 0x80 do b := b + 1
    return b
  return Syntax.ofRange ⟨⟨base + a⟩, ⟨base + b⟩⟩

/-- `inline_c ⸨c| … ⸩ using "m.json"`, or with a string literal. -/
syntax (name := inlineC) "inline_c " (cBlock <|> str) " using " str : term

@[term_elab inlineC] def elabInlineC : TermElab := fun stx _ => do
  let lit := stx[1]
  let some (src, k?) := inlineSource? lit | throwUnsupportedSyntax
  let some man := stx[3].isStrLit? | throwUnsupportedSyntax
  let leanFile ← getFileName
  let unit ← unitName stx
  if (inlineUnitsExt.getState (← getEnv)).contains unit then
    throwError "inline_c: a second inline unit of this file is named '{unit}': give each its own declaration"
  modifyEnv (inlineUnitsExt.modifyState · (·.insert unit))
  let report ← match ← IO.getEnv reportVar with
    | some f => if f.isEmpty then pure false else
      try pure ((← IO.FS.realPath f).toString == (← IO.FS.realPath leanFile).toString)
      catch _ => pure false
    | _ => pure false
  let bytes := src.toUTF8
  match ← inlineIO leanFile man unit bytes report with
  | .error (.text e) => throwError "inline_c: {e}"
  | .error (.diagnostics file ds) =>
    let base := (lit.getPos?.map (·.byteIdx)).bind fun p => k?.map (p + ·)
    let mut anyError := false
    for d in ds do
      let ref := ((base.bind fun b => d.range.bind (mapRange file bytes b))).getD stx
      let msg := m!"inline_c: {d.render}"
      match d.severity with
      | .error => anyError := true; logErrorAt ref msg
      | .warning => logWarningAt ref msg
      | .note => logInfoAt ref msg
    unless anyError do throwError "inline_c: the unit was not elaborated"
    throwAbortTerm
  | .ok (_, some (path, text)) => throwError (reportMarker ++ path ++ "\n" ++ text)
  | .ok (v, none) => return freezeLit v

/-- The messages of `lean --json` in the text `out`: severity, position
and text. -/
def jsonMessages (out : String) : Array (String × String × String) :=
  (out.splitOn "\n").toArray.filterMap fun line => do
    let .ok j := Lean.Json.parse line | none
    let .ok sev := j.getObjValAs? String "severity" | none
    let .ok data := j.getObjValAs? String "data" | none
    let file := (j.getObjValAs? String "fileName").toOption.getD ""
    let pos := match j.getObjVal? "pos" with
      | .ok p => s!"{(p.getObjValAs? Nat "line").toOption.getD 0}:{(p.getObjValAs? Nat "column").toOption.getD 0}"
      | .error _ => "0:0"
    some (sev, s!"{file}:{pos}", data)

/-- `lean-cfront-embed update-inline FILE.lean...`: for each Lean file,
`lake lean FILE -- --json` (Lake's `LAKE`, or `lake` on the `PATH`, in the
current directory, which builds the file's imports first) with `reportVar`
naming it, and writes each record its inline units report
(`reportMarker`). It prints the other errors of `inline_c` (a C
diagnostic, at its place in the Lean file), and fails if there is one. -/
def updateInline (files : List String) : IO UInt32 := do
  let lake := ((← IO.getEnv "LAKE").filter (!·.isEmpty)).getD "lake"
  let mut status : UInt32 := 0
  for f in files do
    let real ← try pure (← IO.FS.realPath f).toString
      catch e => IO.eprintln s!"{f}: cannot resolve the Lean file: {e}"; status := 1; continue
    let out ← IO.Process.output
      { cmd := lake, args := #["lean", f, "--", "--json"], env := #[(reportVar, some real)] }
    let msgs := jsonMessages out.stdout
    let mut seen := false
    for (sev, pos, data) in msgs do
      if data.startsWith reportMarker then
        seen := true
        let rest := (data.drop reportMarker.length).toString
        let (path, text) := match rest.splitOn "\n" with
          | p :: t => (p, "\n".intercalate t)
          | [] => ("", "")
        unless path.endsWith ".json" && (path.splitOn ".records/").length > 1 &&
            (Pinned.Record.parse text).isOk do
          IO.eprintln s!"{pos}: not a record reported by inline_c: {path}"
          status := 1; continue
        if let some d := (System.FilePath.mk path).parent then IO.FS.createDirAll d
        IO.FS.writeFile path text
        IO.println s!"wrote {path}"
      else if data.startsWith "inline_c:" then
        IO.eprintln s!"{pos}: {sev}: {data}"
        if sev == "error" then status := 1
    if !seen && out.exitCode != 0 then
      IO.eprintln out.stdout; IO.eprintln out.stderr
      IO.eprintln s!"{f}: not elaborated"
      status := 1
  return status

end LeanCFrontend.Embed
