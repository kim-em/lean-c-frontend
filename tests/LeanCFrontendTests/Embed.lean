/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Harness
import LeanCFrontend
import LeanCFrontendEmbed

/-!
Unit tests of `include_c`'s entry point (`Embed.includeIO`), on trees in
fresh temporary directories: the manifest's locator in the value (#247).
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

def cleanup : TestCase :=
  ioCheck "the temporary directories are removed" do
    for d in ← madeDirs.get do IO.FS.removeDirAll d
    madeDirs.set #[]
    return none

def suites : List (String × List TestCase) :=
  [("include_c", locator ++ [cleanup])]

end LeanCFrontendTests.EmbedTests
