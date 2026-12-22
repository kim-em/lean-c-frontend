/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Harness
import LeanCFrontend
import LeanCFrontendEmbed

/-!
Unit tests of `include_c`'s entry point (`Embed.includeIO`), on trees in
fresh temporary directories: the manifest's locator in the value (#247),
and the frozen manifest (#463), whose digest the kernel computes.
`tests/embed/run.sh` tests the elaborators themselves in a consumer package.
-/

namespace LeanCFrontendTests.EmbedTests

open LeanCFrontend LeanCFrontend.Pinned

def manifestText : String :=
  "{\"format\":\"cfrontend/manifest\",\"version\":1,\"target\":\"x86_64-linux\",\"dialect\":\"gnu17\"," ++
  "\"roots\":[{\"name\":\"src\",\"package\":\"src\",\"search\":false},{\"name\":\"frontend\"}],\"source\":\"src\"}"

/-- The temporary directories made, which the last test removes. -/
initialize madeDirs : IO.Ref (Array System.FilePath) ← IO.mkRef #[]

/-- A fresh package `top` (with a `lakefile.toml`) holding `files` (path
relative to `top`, contents), with the expected record of each primary
file `rel` of a manifest `m` among `records` written as the update command
writes it. Returns `top`. -/
def package (files : List (String × String)) (records : List (String × String) := [])
    (lakefile := true) : IO String := do
  let base ← IO.FS.createTempDir
  madeDirs.modify (·.push base)
  let top := base / "top"
  IO.FS.createDirAll top
  if lakefile then IO.FS.writeFile (top / "lakefile.toml") "name = \"top\"\n"
  for (p, t) in files do
    if let some d := (top / p).parent then IO.FS.createDirAll d
    IO.FS.writeFile (top / p) t
  for (m, rel) in records do
    let mp := (top / m).toString
    let .ok l ← load mp none | throw (IO.userError s!"load {mp}")
    let .ok r ← run l rel | throw (IO.userError s!"run {rel}")
    let p := recordPath mp rel
    if let some d := (System.FilePath.mk p).parent then IO.FS.createDirAll d
    IO.FS.writeFile p r.record.render
  return top.toString

def ioCheck (name : String) (t : IO (Option String)) : TestCase := { name, run := t }

def has (frag s : String) : Bool := (s.splitOn frag).length > 1

def locator : List TestCase :=
  [ioCheck "include_c records the manifest's path relative to the package root (#247)" do
     let top ← package [("c/m.json", manifestText), ("c/src/f.c", "int f(void) { return 1; }\n"),
                        ("Pkg/Sub/T.lean", "")] [("c/m.json", "f.c")]
     match ← Embed.includeIO (top ++ "/Pkg/Sub/T.lean") "../../c/m.json" "f.c" with
     | .error e => return some e
     | .ok v =>
       if v.manifestPath != "c/m.json" then return some s!"the locator is '{v.manifestPath}'"
       -- From the locator alone: the manifest, its digest and the record.
       let mp := top ++ "/" ++ v.manifestPath
       let .ok m := Manifest.parse (← IO.FS.readFile mp) | return some "the located manifest does not parse"
       if m.digest != v.record.manifest then return some "the located manifest has another digest"
       let .ok r := Record.parse (← IO.FS.readFile (recordPath mp "f.c")) | return some "no record at the locator's"
       return if r == v.record then none else some "the located record differs",
   ioCheck "the locator is the same through another spelling and a symbolic link (#247)" do
     let top ← package [("c/m.json", manifestText), ("c/src/f.c", "int f;\n"), ("T.lean", "")] [("c/m.json", "f.c")]
     let ln ← IO.Process.output { cmd := "ln", args := #["-s", top ++ "/c", top ++ "/alias"] }
     if ln.exitCode != 0 then return some "ln -s failed"
     match ← Embed.includeIO (top ++ "/T.lean") "./alias/../c/./m.json" "f.c" with
     | .error e => return some e
     | .ok v => return if v.manifestPath == "c/m.json" then none else some s!"the locator is '{v.manifestPath}'",
   ioCheck "a manifest named through a symbolic link to it is refused (#247)" do
     let top ← package [("c/m.json", manifestText), ("c/src/f.c", "int f;\n"), ("T.lean", "")] [("c/m.json", "f.c")]
     let ln ← IO.Process.output { cmd := "ln", args := #["-s", "m.json", top ++ "/c/alias.json"] }
     if ln.exitCode != 0 then return some "ln -s failed"
     match ← Embed.includeIO (top ++ "/T.lean") "c/alias.json" "f.c" with
     | .ok v => return some s!"accepted, with the locator '{v.manifestPath}'"
     | .error e => return if has "the manifest is a symbolic link" e then none else some e,
   ioCheck "a manifest outside the Lean file's package is refused (#247)" do
     let top ← package [("c/m.json", manifestText), ("c/src/f.c", "int f;\n"), ("inner/lakefile.lean", ""),
                        ("inner/T.lean", "")] [("c/m.json", "f.c")]
     match ← Embed.includeIO (top ++ "/inner/T.lean") "../c/m.json" "f.c" with
     | .ok _ => return some "accepted"
     | .error e => return if has "is not in the Lake package of the Lean file" e then none else some e,
   ioCheck "a Lean file in no Lake package is refused (#247)" do
     let top ← package [("c/m.json", manifestText), ("c/src/f.c", "int f;\n"), ("T.lean", "")]
       [("c/m.json", "f.c")] (lakefile := false)
     match ← Embed.includeIO (top ++ "/T.lean") "c/m.json" "f.c" with
     | .ok _ => return some "accepted"
     | .error e => return if has "is in no Lake package" e then none else some e]

/-! ## The frozen manifest (#463) -/

open Lean Elab Term in
/-- `manifest_lit% "json"`: the literal of the manifest the text `json`
parses to, as `include_c` freezes it (`Embed.freezeLit`); with `digest`,
the literal of its digest as the compiled code computes it. -/
syntax (name := manifestLit) "manifest_lit% " (&"digest ")? str : term

open Lean Elab Term Embed.ManifestFreeze in
@[term_elab manifestLit] def elabManifestLit : TermElab := fun stx _ => do
  let some text := stx[2].isStrLit? | throwUnsupportedSyntax
  match Manifest.parse text with
  | .ok m => return if stx[1].isNone then Embed.freezeLit m else toExpr m.digest
  | .error e => throwError "manifest_lit%: {e}"

open Lean Elab Command in
/-- `frozen_manifest x := "json"`: `x`, the frozen manifest of `json`, and
`xDigest`, its digest as the compiled code computes it (`manifest_lit%`). -/
syntax (name := frozenManifest) "frozen_manifest " ident " := " str : command

open Lean Elab Command in
@[command_elab frozenManifest] def elabFrozenManifest : CommandElab := fun stx => do
  let id : Ident := ⟨stx[1]⟩
  let text : StrLit := ⟨stx[3]⟩
  let dId := mkIdent (id.getId.appendAfter "Digest")
  elabCommand (← `(def $id : Manifest := manifest_lit% $text))
  elabCommand (← `(def $dId : String := manifest_lit% digest $text))

frozen_manifest plainM := "{\"format\":\"cfrontend/manifest\",\"version\":1,\"target\":\"x86_64-linux\",\"dialect\":\"gnu17\",\"roots\":[{\"name\":\"src\",\"package\":\"src\",\"search\":false},{\"name\":\"frontend\"}],\"source\":\"src\"}"

-- Every member that has a default given but two of the four flags (so a
-- literal with its fields swapped has another digest), strings that need
-- escapes, the other targets and a toolchain root.
frozen_manifest richM := "{\"format\":\"cfrontend/manifest\",\"version\":1,\"target\":\"x86_64-linux-ldbl64\",\"dialect\":\"c11\",\"reject\":[\"stmt-expr\"],\"macros\":[{\"define\":\"Q=\\\"a\\\\b\\\"\"},{\"undef\":\"__GNUC__\"}],\"roots\":[{\"name\":\"src\",\"package\":\"src\",\"search\":false},{\"name\":\"inc\",\"system\":true,\"package\":\"inc\"},{\"name\":\"m\"},{\"name\":\"frontend\"},{\"name\":\"clang\",\"system\":true,\"toolchain\":\"include/clang\"}],\"source\":\"src\",\"date\":\"\\\"Feb  2 2026\\\"\",\"time\":\"\\\"01:02:03\\\"\",\"timestamp\":\"\\\"Mon Feb  2 01:02:03 2026\\\"\",\"elementwiseBuiltins\":true,\"fcommon\":true}"

frozen_manifest armM := "{\"format\":\"cfrontend/manifest\",\"version\":1,\"target\":\"aarch64-linux\",\"dialect\":\"gnu23\",\"roots\":[{\"name\":\"frontend\"},{\"name\":\"s\",\"package\":\".\"}],\"source\":\"s\"}"

open Lean Elab Term Embed.ManifestFreeze in
/-- `wide_manifest% n`: the literal of `plainM`'s manifest with `n` `-D`
options, as `include_c` freezes it. -/
elab "wide_manifest% " n:num : term => do
  let .ok m := Manifest.parse manifestText | throwError "wide_manifest%: the manifest does not parse"
  let ms := (Array.range n.getNat).map fun i => MacroOption.define s!"M{i}={i}"
  return Embed.freezeLit { m with macros := ms }

/-- A wide manifest, as a computable definition, whose literal the
compiler compiles. Its arrays are balanced trees (`Embed.arrayLit`), as a
program's are; an array of a few thousand constructor applications (more
than 2000 `-D` options) needs `noncomputable def`, or a larger
`maxRecDepth`, as a large program does (docs/INTERFACE.md). -/
def wideM : Manifest := wide_manifest% 1000
#guard wideM.macros.size == 1000 && wideM.macros[999]! == .define "M999=999"

/-- Wider, as a noncomputable definition, which the kernel reduces. -/
noncomputable def widerM : Manifest := wide_manifest% 4000
example : widerM.macros.size = 4000 := by decide +kernel
example : widerM.macros[3999]! = .define "M3999=3999" := by decide +kernel

/-- Whether `validate` accepts. -/
def valid (m : Manifest) : Bool := match m.validate with
  | .ok _ => true
  | .error _ => false

-- The kernel computes each digest, as the compiled code does (#463): what
-- a consumer of `Included.manifest` relies on.
set_option maxHeartbeats 200000 in
example : plainM.digest = plainMDigest := by decide +kernel
set_option maxHeartbeats 200000 in
example : richM.digest = richMDigest := by decide +kernel
set_option maxHeartbeats 200000 in
example : armM.digest = armMDigest := by decide +kernel
-- `validate` is checked by the compiled code, here as at elaboration
-- (`Embed.frozenManifest`): the kernel does not reduce it (`String.contains`,
-- `String.splitOn` and subarrays are stuck there).
#guard valid plainM && valid richM && valid armM
-- The control: another manifest has another digest.
set_option maxHeartbeats 200000 in
example : (plainM.digest == armMDigest) = false := by decide +kernel
-- The targets freeze as their constants, which `targetConsts` names.
example : richM.target.name = "x86_64-linux-ldbl64" := by decide +kernel
example : armM.target.name = "aarch64-linux" := by decide +kernel
#guard Embed.targetConsts.map (·.1) == Target.all.map (·.name)

/-- A manifest with the frontend root as a user root: the same digest as
`plainM`'s but for that, and invalid. -/
def badM : Manifest := { plainM with roots := plainM.roots.map fun r =>
  if r.name == frontendRoot then { r with system := false } else r }

def frozen : List TestCase :=
  [ioCheck "include_c freezes the manifest, whose digest is the record's (#463)" do
     let top ← package [("c/m.json", manifestText), ("c/src/f.c", "int f(void) { return 1; }\n"),
                        ("T.lean", "")] [("c/m.json", "f.c")]
     match ← Embed.includeIO (top ++ "/T.lean") "c/m.json" "f.c" with
     | .error e => return some e
     | .ok v =>
       let .ok m := Manifest.parse (← IO.FS.readFile (top ++ "/c/m.json")) | return some "the manifest does not parse"
       if v.manifest.digest != v.record.manifest then return some "the frozen manifest has another digest"
       if v.manifest.toJson.render != m.toJson.render then return some "the frozen manifest is another one"
       return if valid v.manifest then none else some "the frozen manifest is not valid",
   check "the manifest literal evaluates to the parsed manifest (#463)"
     (plainM.toJson.render == ((Manifest.parse manifestText).toOption.map (·.toJson.render)).getD "" &&
      plainM.digest == plainMDigest && richM.digest == richMDigest && armM.digest == armMDigest),
   check "frozenManifest refuses a record that names another digest (#463)"
     (match Embed.frozenManifest plainM { manifest := armMDigest, main := "src/f.c", events := #[] } with
      | .error e => has "but the record names" e
      | .ok _ => false),
   check "frozenManifest refuses an invalid manifest with the record's digest (#463)"
     (match Embed.frozenManifest badM { manifest := badM.digest, main := "src/f.c", events := #[] } with
      | .error e => has "is not valid" e
      | .ok _ => false),
   check "frozenManifest accepts the manifest the record names (#463)"
     (match Embed.frozenManifest richM { manifest := richMDigest, main := "src/f.c", events := #[] } with
      | .error _ => false
      | .ok m => m.digest == richMDigest)]

def cleanup : TestCase :=
  ioCheck "the temporary directories are removed" do
    for d in ← madeDirs.get do IO.FS.removeDirAll d
    madeDirs.set #[]
    return none

def suites : List (String × List TestCase) :=
  [("include_c", locator ++ frozen ++ [cleanup])]

end LeanCFrontendTests.EmbedTests
