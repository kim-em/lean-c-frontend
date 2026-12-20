/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import Lean.Elab.Term
import Lean.Util.Path
import LeanCFrontendEmbed.ToExpr

/-!
# `include_c`

`include_c "f.c" using "m.json"` elaborates the primary file `f.c` (a path
in the manifest's source root) in the pinned environment of the manifest
`m.json` (a path relative to the directory of the Lean file), against its
expected record, and gives the result as a literal of type
`LeanCFrontend.Embed.Included`: the freeze of the elaborated program and of
the environment's record (`freezeLit`: a `let` for each distinct type,
around the value). Consumers compile and prove that literal;
they never re-elaborate. See `docs/INTERFACE.md`, *Embedding C in Lean*.
-/

namespace LeanCFrontend.Embed

open Lean Elab Term

/-- What `include_c` and `inline_c` give: the checked program, with its
warnings, the record of the pinned environment it was elaborated in, where
the manifest is and the manifest itself, and the primary source's bytes. -/
structure Included where
  elaborated : Elaborated
  record : Pinned.Record
  /-- The manifest's locator (#247): its path relative to the root of the
  Lake package of the Lean file that elaborated it (`packageRoot`), with
  `/` between components and no `.` or `..` (`c/M.json`). From it a
  consumer finds the manifest, whose SHA-256 is `record.manifest`, its
  expected records (`Pinned.recordPath`: `c/M.records/f.c.json`) and its
  package roots, and checks every hash. -/
  manifestPath : String
  /-- The manifest itself (#463), as elaborated: the literal of the value
  read from the file at `manifestPath`, frozen as the record is. Its
  digest is `record.manifest` and it passes `Manifest.validate`: both are
  checked at elaboration (`frozenManifest`), and both reduce in the kernel
  (`Json.render` and `Sha256` are structural), so a consumer can rely on
  `manifest.digest = record.manifest` by `decide +kernel` without the
  manifest file. -/
  manifest : Pinned.Manifest
  /-- The primary source exactly as elaborated: for `include_c`, the
  primary file's bytes, whose SHA-256 is the record's first read; for
  `inline_c`, the unit's bytes as written in the Lean file. So a consumer
  that compiles the unit (a Lake facet with a C compiler) has the bytes
  the frontend elaborated without reading the file or the Lean source
  again. Frozen as a byte array literal. -/
  source : ByteArray

-- The manifest's freeze is scoped (`ManifestFreeze`): its target is
-- frozen by name, right for the manifests `include_c` and `inline_c`
-- check (`frozenManifest`), which are the values of this type.
open ManifestFreeze in
derive_freeze Included

/-- The toolchain's sysroot, for the toolchain roots: that of the running
Lean, the directory above the one of its executable (`bin/lean`), not
the `lean` on the `PATH` or `LEAN_SYSROOT`, which may be another
toolchain's. Only in the elaborator, whose executable is Lean. -/
def sysroot : IO String := do
  let app ← IO.appPath
  match app.parent.bind (·.parent) with
  | some d => return d.toString
  | none => throw (IO.userError s!"the Lean executable '{app}' is not in a toolchain's bin directory")

/-- The root of the Lake package of the file `file`: the nearest of the
real directory of `file` and the directories above it with a
`lakefile.lean` or a `lakefile.toml`. -/
def packageRoot (file : String) : IO (Except String String) := do
  let dir ← try pure (← IO.FS.realPath (Pinned.dirName file)).toString
    catch e => return .error s!"cannot resolve the directory of '{file}': {e}"
  let mut d? := some dir
  while h : d?.isSome do
    let d := d?.get h
    for ext in ["lean", "toml"] do
      if ← System.FilePath.pathExists (Pinned.joinDisk d ("lakefile." ++ ext)) then return .ok d
    d? := Pinned.parentDir? d
  return .error s!"'{file}' is in no Lake package (no directory above it has a lakefile.lean or lakefile.toml), \
    so the manifest's location cannot be recorded relative to one"

/-- The locator of the manifest at `manifest` used from the Lean file
`leanFile` (`Included.manifestPath`): the manifest's real path relative to
the real path of the file's package root, which must contain it. The
manifest file itself must not be a symbolic link (#247): `Pinned.load`
binds its package roots relative to the directory the path names, and its
expected records are named after the path's last component, so a link in
another directory or under another name would give the frozen locator
another manifest context than the one elaborated. (A symbolic link among
the directories above it is resolved by the system alike for all three.) -/
def manifestLocator (leanFile manifest : String) : IO (Except String String) := do
  let root ← match ← packageRoot leanFile with
    | .ok r => pure r
    | .error e => return .error e
  let real ← try pure (← IO.FS.realPath manifest).toString
    catch e => return .error s!"{manifest}: cannot resolve the manifest: {e}"
  let viaDir ← try pure (some (Pinned.joinDisk (← IO.FS.realPath (Pinned.dirName manifest)).toString
      (((manifest.splitOn "/").getLast?).getD manifest)))
    catch _ => pure none
  unless viaDir == some real do
    return .error s!"{manifest}: the manifest is a symbolic link (to '{real}'); name the manifest file itself after `using`, \
      since its package roots and expected records are found from the path that names it"
  let pre := if root.endsWith "/" then root else root ++ "/"
  unless real.startsWith pre do
    return .error s!"{manifest}: the manifest ('{real}') is not in the Lake package of the Lean file ('{root}'), \
      so its location cannot be recorded relative to the package"
  return .ok (real.drop pre.length).toString

/-- The manifest `m` that the value of a unit with the record `r` freezes
(`Included.manifest`), or why it cannot be: its digest must be the one the
record names, it must pass `Manifest.validate`, and its target must be one
that freezes as a constant (`targetConst?`). -/
def frozenManifest (m : Pinned.Manifest) (r : Pinned.Record) : Except String Pinned.Manifest := do
  if m.digest != r.manifest then
    throw s!"internal error: the manifest has the digest {m.digest}, but the record names {r.manifest}"
  if let .error e := m.validate then throw s!"internal error: the manifest is not valid: {e}"
  if (targetConst? m.target.name).isNone then
    throw s!"the manifest's target '{m.target.name}' cannot be frozen (it is not among Target.all)"
  return m

/-- Elaborate the primary file `rel` with the manifest `man` (relative to
the directory of the Lean file `leanFile`) against its expected record:
the value, or the error text. -/
def includeIO (leanFile man rel : String) : IO (Except String Included) := do
  let manifest := (System.FilePath.mk (Pinned.dirName leanFile) / man).toString
  let l ← match ← Pinned.load manifest (some (← sysroot)) with
    | .ok l => pure l
    | .error e => return .error e
  let manifestPath ← match ← manifestLocator leanFile manifest with
    | .ok p => pure p
    | .error e => return .error e
  let expected ← match ← Pinned.readExpected l rel with
    | .ok r => pure r
    | .error e => return .error e
  match ← Pinned.checked l rel expected with
  | .ok (e, r) =>
    match frozenManifest l.manifest r.record with
    | .ok manifest => return .ok { elaborated := e, record := r.record, manifestPath, manifest, source := r.source }
    | .error e => return .error s!"{manifest}: {e}"
  | .error ds => return .error ("\n".intercalate (ds.toList.map (·.render)))

/-- `include_c "f.c" using "m.json"`. -/
syntax (name := includeC) "include_c " str " using " str : term

@[term_elab includeC] def elabIncludeC : TermElab := fun stx _ => do
  let some rel := stx[1].isStrLit? | throwUnsupportedSyntax
  let some man := stx[3].isStrLit? | throwUnsupportedSyntax
  match ← includeIO (← getFileName) man rel with
  | .ok v => return freezeLit v
  | .error e => throwError "include_c: {e}"

end LeanCFrontend.Embed
