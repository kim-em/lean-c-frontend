/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Harness
import LeanCFrontend

/-!
Unit tests for pinned environments (#191; `LeanCFrontend.Pinned`): manifests
and logical paths, the refusal of absolute names and of paths that leave
every root, the record of lookups (misses included), reads and canonical
identities, the comparison with an expected record and its replay, and the
equivalence of the recorded environment with `elaborateBytes`. Each test
builds its own tree of files in a fresh temporary directory.
-/

namespace LeanCFrontendTests.PinnedTests

open LeanCFrontend LeanCFrontend.Pinned

def manifestText (extra : String := "") : String :=
  "{\"format\":\"cfrontend/manifest\",\"version\":1,\"target\":\"x86_64-linux\",\"dialect\":\"gnu23\"," ++
  "\"roots\":[{\"name\":\"src\",\"package\":\"src\",\"search\":false},{\"name\":\"inc2\",\"package\":\"inc2\"}," ++
  "{\"name\":\"inc\",\"package\":\"inc\"},{\"name\":\"frontend\"}],\"source\":\"src\"" ++ extra ++ "}"

/-- The temporary directories made, which the last test removes. -/
initialize madeDirs : IO.Ref (Array System.FilePath) ← IO.mkRef #[]

def tempDir : IO System.FilePath := do
  let d ← IO.FS.createTempDir
  madeDirs.modify (·.push d)
  return d

/-- A fresh tree: the manifest `c/m.json`, and `files` (path relative to
`c/`, contents). Returns the manifest's path. -/
def tree (files : List (String × String)) (manifest := manifestText) : IO String := do
  let root ← tempDir
  let c := root / "c"
  for d in ["src", "inc", "inc2"] do IO.FS.createDirAll (c / d)
  IO.FS.writeFile (c / "m.json") manifest
  for (p, t) in files do
    if let some d := (c / p).parent then IO.FS.createDirAll d
    IO.FS.writeFile (c / p) t
  return (c / "m.json").toString

def loadM (m : String) : IO Loaded := do
  match ← load m none with
  | .ok l => return l
  | .error e => throw (IO.userError e)

/-- Elaborate `main.c` against the record written now (as the update
command writes it), after `change` alters the tree: the diagnostic
identifiers and messages of the result, or `[]` with the program. -/
def afterChange (files : List (String × String)) (change : String → IO Unit) :
    IO (List String × Option Elaborated) := do
  let m ← tree files
  let l ← loadM m
  let some r := (← run l "main.c").toOption | throw (IO.userError "no run")
  let dir := (System.FilePath.mk m).parent.get!.toString
  change dir
  match ← checked (← loadM m) "main.c" (some r.record) with
  | .ok (e, _) => return ([], some e)
  | .error ds => return (ds.toList.map fun d => d.id ++ ": " ++ d.message, none)

def has (frag : String) (xs : List String) : Bool := xs.any fun x => (x.splitOn frag).length > 1

/-- A test that fails with `msg` unless `t` holds. -/
def ioCheck (name : String) (t : IO (Option String)) : TestCase := { name, run := t }

def expectHas (what : String) (xs : List String) (frag : String) : Option String :=
  if has frag xs then none else some s!"{what}: expected '{frag}' in {xs}"

/-- The diagnostic `id` with a message containing `frag` is among `xs`
(each `id: message`). -/
def expectDiag (xs : List String) (id frag : String) : Option String :=
  expectHas "diagnostics" xs (id ++ ": " ++ frag)

def mainFiles : List (String × String) :=
  [("src/main.c", "#include <a.h>\n#include \"local.h\"\n#if __has_include(<missing.h>)\n#error\n#endif\nconst char *f = __FILE__;\nint v = LOCAL;\n"),
   ("src/local.h", "#define LOCAL 3\n"),
   ("inc/a.h", "#pragma once\nstatic const char *g = __FILE__;\n")]

def manifests : List TestCase :=
  [checkEq "a manifest round-trips" ((Manifest.parse (manifestText)).map (fun m =>
      (Manifest.parse m.toJson.render).map (·.digest == m.digest)) |>.toOption.bind (·.toOption)) (some true),
   check "a manifest without the frontend root is refused"
     ((Manifest.parse ("{\"format\":\"cfrontend/manifest\",\"version\":1,\"target\":\"x86_64-linux\",\"dialect\":\"gnu17\"," ++
        "\"roots\":[{\"name\":\"src\",\"package\":\"src\"}],\"source\":\"src\"}")).toOption.isNone),
   check "a source root that is not a root is refused"
     ((Manifest.parse ((manifestText).replace "\"source\":\"src\"" "\"source\":\"nope\"")).toOption.isNone),
   check "a root named twice is refused"
     ((Manifest.parse ((manifestText).replace "\"inc2\"" "\"inc\"")).toOption.isNone),
   check "an unknown member is refused" ((Manifest.parse (manifestText ",\"sysroot\":\"/x\"")).toOption.isNone),
   -- The elementwise builtins' setting (#195): omitted when off, so
   -- manifests written before it keep their digests; part of the digest
   -- when on, and of the environment.
   check "the elementwise builtins' setting is part of the manifest and its digest" (Id.run do
     let some off := (Manifest.parse manifestText).toOption | return false
     let some on := (Manifest.parse (manifestText ",\"elementwiseBuiltins\":true")).toOption | return false
     let some off' := (Manifest.parse (manifestText ",\"elementwiseBuiltins\":false")).toOption | return false
     let rt := (Manifest.parse on.toJson.render).toOption
     return !off.elementwiseBuiltins && on.elementwiseBuiltins && off'.digest == off.digest &&
       on.digest != off.digest && (rt.map (·.digest)) == some on.digest &&
       on.env.elementwiseBuiltins && !off.env.elementwiseBuiltins &&
       !((off.toJson.render.splitOn "elementwise").length > 1)),
   check "a setting that is not a boolean is refused"
     ((Manifest.parse (manifestText ",\"elementwiseBuiltins\":1")).toOption.isNone),
   -- The minimal <math.h> (#296): the same, and the predefined set differs
   -- by the macro that selects it, alone.
   check "the minimal math.h setting is part of the manifest, its digest and its predefined set" (Id.run do
     let some off := (Manifest.parse manifestText).toOption | return false
     let some on := (Manifest.parse (manifestText ",\"minimalMath\":true")).toOption | return false
     let some off' := (Manifest.parse (manifestText ",\"minimalMath\":false")).toOption | return false
     let rt := (Manifest.parse on.toJson.render).toOption
     let .ok sOn := on.predefines | return false
     let .ok sOff := off.predefines | return false
     let lOn := (sOn.splitOn "\n").filter (!·.isEmpty)
     let lOff := (sOff.splitOn "\n").filter (!·.isEmpty)
     return !off.minimalMath && on.minimalMath && off'.digest == off.digest &&
       on.digest != off.digest && (rt.map (·.digest)) == some on.digest &&
       on.env.minimalMath && !off.env.minimalMath &&
       !((off.toJson.render.splitOn "minimalMath").length > 1) &&
       lOn.filter (!lOff.contains ·) == ["#define __LEAN_C_FRONTEND_MINIMAL_MATH__ 1"] &&
       lOff.all lOn.contains && on.predefinesDigest.toOption != off.predefinesDigest.toOption),
   check "a minimal math.h setting that is not a boolean is refused"
     ((Manifest.parse (manifestText ",\"minimalMath\":\"yes\"")).toOption.isNone),
   -- `-fcommon` (#419): the same, and the predefined set does not change.
   check "the -fcommon setting is part of the manifest and its digest, not of the predefined set" (Id.run do
     let some off := (Manifest.parse manifestText).toOption | return false
     let some on := (Manifest.parse (manifestText ",\"fcommon\":true")).toOption | return false
     let some off' := (Manifest.parse (manifestText ",\"fcommon\":false")).toOption | return false
     let rt := (Manifest.parse on.toJson.render).toOption
     return !off.fcommon && on.fcommon && off'.digest == off.digest &&
       on.digest != off.digest && (rt.map (·.digest)) == some on.digest &&
       on.env.fcommon && !off.env.fcommon && on.env.toOptions.fcommon &&
       !((off.toJson.render.splitOn "fcommon").length > 1) &&
       on.predefinesDigest.toOption == off.predefinesDigest.toOption),
   check "an -fcommon setting that is not a boolean is refused"
     ((Manifest.parse (manifestText ",\"fcommon\":\"yes\"")).toOption.isNone),
   -- `--empty-params-as-void` (#430): the same.
   check "the --empty-params-as-void setting is part of the manifest and its digest, not of the predefined set" (Id.run do
     let some off := (Manifest.parse manifestText).toOption | return false
     let some on := (Manifest.parse (manifestText ",\"emptyParamsAsVoid\":true")).toOption | return false
     let some off' := (Manifest.parse (manifestText ",\"emptyParamsAsVoid\":false")).toOption | return false
     let rt := (Manifest.parse on.toJson.render).toOption
     return !off.emptyParamsAsVoid && on.emptyParamsAsVoid && off'.digest == off.digest &&
       on.digest != off.digest && (rt.map (·.digest)) == some on.digest &&
       on.env.emptyParamsAsVoid && !off.env.emptyParamsAsVoid && on.env.toOptions.emptyParamsAsVoid &&
       !((off.toJson.render.splitOn "emptyParamsAsVoid").length > 1) &&
       on.predefinesDigest.toOption == off.predefinesDigest.toOption),
   check "an --empty-params-as-void setting that is not a boolean is refused"
     ((Manifest.parse (manifestText ",\"emptyParamsAsVoid\":\"yes\"")).toOption.isNone)]

def paths : List TestCase :=
  let m := (Manifest.parse manifestText).toOption.get!
  let dirs := #[("src", "/r/c/src"), ("inc2", "/r/c/inc2"), ("inc", "/r/c/inc")]
  let at_ (p : String) := (resolve m dirs p).toOption
  [checkEq "a logical path" (at_ "inc/sys/a.h") (some (.disk "/r/c/inc/sys/a.h")),
   checkEq "a path through . and .. inside its root" (at_ "src/x/./../a.h") (some (.disk "/r/c/src/x/./../a.h")),
   checkEq "an absolute name is refused" (at_ "/usr/include/stdio.h") none,
   checkEq "a path leaving its root for another is accepted" (at_ "src/../inc/a.h") (some (.disk "/r/c/src/../inc/a.h")),
   checkEq "a path leaving every root is refused" (at_ "src/../../etc/passwd") none,
   checkEq "a path leaving every root for a sibling is refused" (at_ "src/../srcx/a.h") none,
   checkEq "a path in no root is refused" (at_ "elsewhere/a.h") none,
   checkEq "a frontend path is normalized" (at_ "frontend/./sub/../stddef.h") (some (.frontend "stddef.h")),
   checkEq "a path leaving the frontend's root is refused" (at_ "frontend/../x.h") none]

def runs : List TestCase :=
  [ioCheck "the elementwise builtins in a pinned environment (#195): __has_builtin, elaboration and the record" do
     let src := "#if !__has_builtin(__builtin_elementwise_minimum)\n#error no\n#endif\n" ++
       "double f(double a, double b) { return __builtin_elementwise_minimum(a, b); }\n"
     let files := [("src/main.c", src)]
     let mOn ← tree files (manifestText ",\"elementwiseBuiltins\":true")
     let mOff ← tree files
     let some on := (← run (← loadM mOn) "main.c").toOption | return some "no run"
     let some off := (← run (← loadM mOff) "main.c").toOption | return some "no run"
     let .ok e := on.result | return some "not elaborated with the setting"
     if off.result.toOption.isSome then return some "elaborated without the setting"
     if on.record.manifest == off.record.manifest then return some "the records' manifests agree"
     -- The record made with the setting does not match the manifest without it.
     if (on.record.firstDifference off.record).isNone then return some "the records agree"
     match elaborateBytes on.env on.source on.file with
     | .ok e' => return if e'.program == e.program then none else some "elaborateBytes differs"
     | .error _ => return some "elaborateBytes fails",
   ioCheck "the minimal math.h in a pinned environment (#296): the macro, and the record's manifest and predefined set" do
     let src := "#ifndef __LEAN_C_FRONTEND_MINIMAL_MATH__\n#error no\n#endif\nint x;\n"
     let files := [("src/main.c", src)]
     let mOn ← tree files (manifestText ",\"minimalMath\":true")
     let mOff ← tree files
     let some on := (← run (← loadM mOn) "main.c").toOption | return some "no run"
     let some off := (← run (← loadM mOff) "main.c").toOption | return some "no run"
     let .ok _ := on.result | return some "not elaborated with the setting"
     if off.result.toOption.isSome then return some "elaborated without the setting"
     if on.record.manifest == off.record.manifest then return some "the records' manifests agree"
     if on.record.predefines == off.record.predefines then return some "the records' predefined sets agree"
     if (on.record.firstDifference off.record).isNone then return some "the records agree"
     return none,
   ioCheck "-fcommon in a pinned environment (#419): common symbols, and the record's manifest" do
     let files := [("src/main.c", "int n;\nint m __attribute__((nocommon));\n")]
     let mOn ← tree files (manifestText ",\"fcommon\":true")
     let mOff ← tree files
     let some on := (← run (← loadM mOn) "main.c").toOption | return some "no run"
     let some off := (← run (← loadM mOff) "main.c").toOption | return some "no run"
     let .ok e := on.result | return some "not elaborated with the setting"
     let .ok e0 := off.result | return some "not elaborated without the setting"
     let flags (p : Ast.Program) := p.globals.toList.map fun g => (g.name, g.common, g.nocommon)
     if flags e.program != [("n", true, false), ("m", false, true)] then return some "with the setting"
     if flags e0.program != [("n", false, false), ("m", false, true)] then return some "without the setting"
     if on.record.manifest == off.record.manifest then return some "the records' manifests agree"
     if (on.record.firstDifference off.record).isNone then return some "the records agree"
     match elaborateBytes on.env on.source on.file with
     | .ok e' => return if e'.program == e.program then none else some "elaborateBytes differs"
     | .error _ => return some "elaborateBytes fails",
   ioCheck "--empty-params-as-void in a pinned environment (#430, #460): the definition's C17 type, and the record's manifest" do
     let files := [("src/main.c", "void f();\nvoid f() {}\nvoid g(void) { f(); }\n")]
     -- (In gnu17: the manifests' gnu23 has `(void)` for `()` already.)
     let mOn ← tree files ((manifestText ",\"emptyParamsAsVoid\":true").replace "gnu23" "gnu17")
     let mOff ← tree files ((manifestText).replace "gnu23" "gnu17")
     let some on := (← run (← loadM mOn) "main.c").toOption | return some "no run"
     let some off := (← run (← loadM mOff) "main.c").toOption | return some "no run"
     let .ok e := on.result | return some "not elaborated with the setting"
     let .ok e0 := off.result | return some "not elaborated without the setting"
     -- The setting only refuses programs (#460): this one is as without it.
     let proto (p : Ast.Program) := p.functions.toList.map fun f => (f.name, f.type.prototyped)
     if proto e0.program != [("f", false), ("g", true)] then return some "without the setting"
     if e.program != e0.program then return some "the setting changes the program"
     if on.record.manifest == off.record.manifest then return some "the records' manifests agree"
     if (on.record.firstDifference off.record).isNone then return some "the records agree"
     match elaborateBytes on.env on.source on.file with
     | .ok e' => return if e'.program == e.program then none else some "elaborateBytes differs"
     | .error _ => return some "elaborateBytes fails",
   ioCheck "logical paths, the record, and the equivalence with elaborateBytes" do
     let m ← tree mainFiles
     let l ← loadM m
     let some r := (← run l "main.c").toOption | return some "no run"
     let .ok e := r.result | return some "not elaborated"
     let strs := e.program.strings.toList.map fun s => String.ofList (s.units.toList.dropLast.map Char.ofNat)
     let evs := r.record.events.toList
     if !(strs.contains "src/main.c" && strs.contains "inc/a.h") then return some s!"__FILE__: {strs}"
     if !(evs.contains (.lookup "inc2/a.h" false) && evs.contains (.lookup "inc/a.h" true) &&
          evs.contains (.lookup "frontend/missing.h" false)) then return some s!"lookups: {repr evs}"
     if evs.head? != some (.read "src/main.c" (some (Sha256.hexDigest (← IO.FS.readBinFile ((System.FilePath.mk m).parent.get! / "src/main.c"))))) then
       return some "the primary file is not read first"
     if (Record.parse r.record.render).toOption != some r.record then return some "the record does not round-trip"
     match elaborateBytes r.env r.source r.file with
     | .ok e' => return if e'.program == e.program then none else some "elaborateBytes differs"
     | .error _ => return some "elaborateBytes fails",
   ioCheck "two checkouts at different paths give the same record and program" do
     let m1 ← tree mainFiles
     let m2 ← tree mainFiles
     let some r1 := (← run (← loadM m1) "main.c").toOption | return some "no run"
     let some r2 := (← run (← loadM m2) "main.c").toOption | return some "no run"
     if m1 == m2 then return some "the same tree"
     if r1.record != r2.record then return some "the records differ"
     match r1.result, r2.result with
     | .ok a, .ok b => return if a.program == b.program then none else some "the programs differ"
     | _, _ => return some "not elaborated",
   ioCheck "an absolute name is refused" do
     let (ds, _) ← afterChange [("src/main.c", "#include \"/etc/passwd\"\n")] fun _ => pure ()
     return expectDiag ds "pinned.path" "the absolute name '/etc/passwd'",
   ioCheck "a path leaving every root through .. is refused" do
     let (ds, _) ← afterChange [("src/main.c", "#include \"../../a.h\"\n"), ("inc/a.h", "")] fun _ => pure ()
     return expectDiag ds "pinned.path" "'src/../../a.h' leaves every root",
   ioCheck "a path leaving its root for another through .. is accepted" do
     let (ds, e) ← afterChange [("src/main.c", "#include \"../inc/a.h\"\nint w = A;\n"), ("inc/a.h", "#define A 1\n")]
       fun _ => pure ()
     return if e.isSome then none else some s!"{ds}",
   ioCheck "a frontend header is found through ." do
     let (ds, e) ← afterChange [("src/main.c", "#include <./__lean_cfront_features.h>\n#include <x/../__lean_cfront_features.h>\nint v;\n")] fun _ => pure ()
     return if e.isSome then none else some s!"{ds}",
   ioCheck "a query leaving every root through .. is a path error, not a miss" do
     let (ds, _) ← afterChange [("src/main.c", "#if __has_include(<../x.h>)\n#endif\nint v;\n")] fun _ => pure ()
     return expectDiag ds "pinned.path" "'inc2/../x.h' leaves every root",
   ioCheck "a primary file named absolutely or outside the source root is refused" do
     let m ← tree mainFiles
     let l ← loadM m
     match ← run l "/main.c", ← run l "../src/main.c" with
     | .error a, .error b =>
       if has "absolute name" [a] && has "leaves the source root" [b] then return none
       return some s!"{a}; {b}"
     | _, _ => return some "accepted",
   ioCheck "a primary file that is a symbolic link out of every root is refused" do
     let m ← tree []
     let dir := (System.FilePath.mk m).parent.get!
     let outside ← tempDir
     IO.FS.writeFile (outside / "main.c") "int x;\n"
     let _ ← IO.Process.output { cmd := "ln", args := #["-s", (outside / "main.c").toString, (dir / "src/main.c").toString] }
     match ← run (← loadM m) "main.c" with
     | .ok _ => return some "accepted"
     | .error e => return if has "leaves every root" [e] then none else some e,
   ioCheck "a path leaving every root through a symbolic link is refused" do
     let m ← tree [("src/main.c", "#include <out.h>\n")]
     let dir := (System.FilePath.mk m).parent.get!
     let outside ← tempDir
     IO.FS.writeFile (outside / "out.h") "int x;\n"
     let _ ← IO.Process.output { cmd := "ln", args := #["-s", (outside / "out.h").toString, (dir / "inc/out.h").toString] }
     match ← checked (← loadM m) "main.c" none with
     | .ok _ => return some "accepted"
     | .error ds =>
       return expectDiag (ds.toList.map fun d => d.id ++ ": " ++ d.message) "pinned.path" "'inc/out.h' leaves every root",
   ioCheck "no expected record is an error" do
     let m ← tree mainFiles
     match ← checked (← loadM m) "main.c" none with
     | .ok _ => return some "accepted"
     | .error ds => return expectHas "diagnostics" (ds.toList.map (·.id)) "pinned.record-missing",
   ioCheck "the record written now is accepted" do
     let (ds, e) ← afterChange mainFiles fun _ => pure ()
     return if e.isSome then none else some s!"{ds}",
   ioCheck "a file added earlier in the search list is reported" do
     let (ds, _) ← afterChange mainFiles fun d => IO.FS.writeFile (d ++ "/inc2/a.h") "\n"
     return expectDiag ds "pinned.drift" "inc2/a.h: a file is now found here",
   ioCheck "a missing resource that has appeared is reported" do
     let (ds, _) ← afterChange mainFiles fun d => IO.FS.writeFile (d ++ "/inc/missing.h") "\n"
     return expectDiag ds "pinned.drift" "inc/missing.h: a file is now found here",
   ioCheck "a changed byte is reported" do
     let (ds, _) ← afterChange mainFiles fun d => IO.FS.writeFile (d ++ "/src/local.h") "#define LOCAL 4\n"
     return expectDiag ds "pinned.drift" "src/local.h: the file's bytes differ",
   ioCheck "changed line endings are reported" do
     let (ds, _) ← afterChange mainFiles fun d => IO.FS.writeFile (d ++ "/src/local.h") "#define LOCAL 3\r\n"
     return expectDiag ds "pinned.drift" "src/local.h: the file's bytes differ",
   ioCheck "a symbolic link retargeted to a byte-identical copy is reported" do
     let files := [("src/main.c", "#include <b.h>\n#include <b.h>\nint v = B;\n"),
                   ("inc/real.h", "#pragma once\n#define B 1\n"), ("inc/copy.h", "#pragma once\n#define B 1\n")]
     let m ← tree files
     let dir := (System.FilePath.mk m).parent.get!
     let ln (t : String) := IO.Process.output { cmd := "ln", args := #["-sfn", t, (dir / "inc/b.h").toString] }
     let _ ← ln "real.h"
     let some r := (← run (← loadM m) "main.c").toOption | return some "no run"
     let _ ← ln "copy.h"
     match ← checked (← loadM m) "main.c" (some r.record) with
     | .ok _ => return some "accepted"
     | .error ds =>
       return expectDiag (ds.toList.map fun d => d.id ++ ": " ++ d.message) "pinned.drift" "inc/b.h: the file's canonical identity is now 'inc/copy.h'",
   ioCheck "a #pragma once header through a symbolic link and its real name is one file" do
     let m ← tree [("src/main.c", "#include <link.h>\n#include <a.h>\n"),
                   ("inc/a.h", "#pragma once\nstruct S { int a; };\n")]
     let dir := (System.FilePath.mk m).parent.get!
     let _ ← IO.Process.output { cmd := "ln", args := #["-s", "a.h", (dir / "inc/link.h").toString] }
     let l ← loadM m
     let some r := (← run l "main.c").toOption | return some "no run"
     if !(r.result matches .ok _) then return some "not elaborated"
     match ← checked l "main.c" (some r.record) with
     | .ok _ => return none
     | .error ds => return some s!"{ds.toList.map (·.render)}",
   ioCheck "a recorded miss that becomes a symbolic link out of every root fails the replay" do
     let m ← tree mainFiles
     let l ← loadM m
     let some r := (← run l "main.c").toOption | return some "no run"
     let outside ← tempDir
     IO.FS.writeFile (outside / "missing.h") "\n"
     let dir := (System.FilePath.mk m).parent.get!
     let _ ← IO.Process.output { cmd := "ln", args := #["-s", (outside / "missing.h").toString, (dir / "inc2/missing.h").toString] }
     match ← replay l r.record with
     | some d => return if has "leaves every root" [d] then none else some d
     | none => return some "the replay accepts it",
   ioCheck "a symbolic link used only by __has_include, retargeted to a byte-identical copy, is reported" do
     let files := [("src/main.c", "#if !__has_include(<b.h>)\n#error\n#endif\nint v;\n"),
                   ("inc/real.h", "\n"), ("inc/copy.h", "\n")]
     let m ← tree files
     let dir := (System.FilePath.mk m).parent.get!
     let ln (t : String) := IO.Process.output { cmd := "ln", args := #["-sfn", t, (dir / "inc/b.h").toString] }
     let _ ← ln "real.h"
     let some r := (← run (← loadM m) "main.c").toOption | return some "no run"
     let _ ← ln "copy.h"
     match ← checked (← loadM m) "main.c" (some r.record) with
     | .ok _ => return some "accepted"
     | .error ds =>
       return expectDiag (ds.toList.map fun d => d.id ++ ": " ++ d.message) "pinned.drift" "inc/b.h: the file's canonical identity is now 'inc/copy.h'",
   ioCheck "a file found only by __has_include is not read" do
     let m ← tree [("src/main.c", "#if !__has_include(<q.h>)\n#error\n#endif\nint v;\n"), ("inc/q.h", "int q;\n")]
     let some r := (← run (← loadM m) "main.c").toOption | return some "no run"
     let .ok _ := r.result | return some "not elaborated"
     if r.record.events.any (· matches .read "inc/q.h" _) then return some "read"
     match r.env.files.get? "inc/q.h" with
     | some e => return if !e.readable && e.contents.isEmpty then none else some "its bytes are in the environment"
     | none => return some "not in the environment",
   -- #594: `__has_include_next` in the main file searches its directory,
   -- and the record says so; the replay agrees.
   ioCheck "__has_include_next in the main file is recorded as a search of its directory" do
     let m ← tree [("src/main.c", "#if !__has_include_next(\"here.h\")\n#error\n#endif\nint v;\n"),
       ("src/here.h", "\n")]
     let l ← loadM m
     let some r := (← run l "main.c").toOption | return some "no run"
     if !(r.result matches .ok _) then return some "not elaborated"
     let q := Event.query (.find "__has_include_next" "here.h" true (some "src/") 0 (some "src/here.h"))
     if !r.record.events.contains q then return some s!"{repr r.record.events}"
     return (← replay l r.record),
   ioCheck "a FIFO is not a file, and is never opened" do
     let m ← tree [("src/main.c", "#if __has_include(<f.h>)\n#error\n#endif\nint v;\n")]
     let dir := (System.FilePath.mk m).parent.get!
     let _ ← IO.Process.output { cmd := "mkfifo", args := #[(dir / "inc/f.h").toString] }
     let some r := (← run (← loadM m) "main.c").toOption | return some "no run"
     let .ok _ := r.result | return some "not elaborated"
     return if r.record.events.contains (.lookup "inc/f.h" false) then none else some s!"{repr r.record.events}",
   ioCheck "each query is recorded with its parameters and its answer" do
     let files := [("src/main.c",
         "#include <a.h>\n#if __has_embed(\"d.bin\" limit(0)) != 2 || __has_embed(\"d.bin\" limit(1)) != 1\n#error\n#endif\nint v;\n"),
       ("src/d.bin", "xy"), ("inc/a.h", "\n")]
     let m ← tree files
     let l ← loadM m
     let some r := (← run l "main.c").toOption | return some "no run"
     if !(r.result matches .ok _) then return some "not elaborated"
     let evs := r.record.events.toList
     let e0 := Event.query (.embed "__has_embed" "src/d.bin" (some 0) true (some 2))
     let e1 := Event.query (.embed "__has_embed" "src/d.bin" (some 1) true (some 1))
     let inc := Event.query (.find "#include" "a.h" false none 0 (some "inc/a.h"))
     if !(evs.contains e0 && evs.contains e1 && evs.contains inc) then return some s!"{repr evs}"
     if (Record.parse r.record.render).toOption != some r.record then return some "the record does not round-trip"
     -- A record whose answer differs fails the replay.
     let e1' := Event.query (.embed "__has_embed" "src/d.bin" (some 1) true (some 2))
     let bad := { r.record with events := r.record.events.map fun e => if e == e1 then e1' else e }
     match ← replay l bad with
     | some d => return if has "__has_embed of 'src/d.bin' limit(1) was 1" [d] then none else some d
     | none => return some "the replay accepts a changed answer",
   ioCheck "the equivalence check takes linear time on shared types" do
     -- Two functions each build a chain of 40 typedefs, the last 2^40 nodes
     -- as a tree, equal but built separately: the derived `BEq` of the two
     -- programs would not finish.
     let chain := "  typedef int T0;\n" ++ String.join ((List.range 40).map fun i =>
       s!"  typedef T{i} (*T{i + 1})(T{i});\n") ++ "  T40 x; (void)x;\n"
     let src := s!"void f(void) \{\n{chain}}\nvoid g(void) \{\n{chain}}\n"
     let (ds, e) ← afterChange [("src/main.c", src)] fun _ => pure ()
     return if e.isSome then none else some s!"{ds}",
   check "programs are compared exactly, typedef names included"
     (match elaborate (Env.x86_64LinuxGlibc #[]) "typedef int I; I x;",
            elaborate (Env.x86_64LinuxGlibc #[]) "typedef int I; int x;" with
      | .ok a, .ok b => !sameProgram a.program b.program && sameProgram a.program a.program
      | _, _ => false),
   ioCheck "__has_embed records its resource, and its answer follows its parameters" do
     let files := [("src/main.c",
         "#if __has_embed(\"d.bin\" limit(0)) != 2 || __has_embed(\"d.bin\" limit(1)) != 1 || __has_embed(\"none.bin\") != 0\n#error\n#endif\nint v;\n"),
       ("src/d.bin", "xy")]
     let m ← tree files
     let some r := (← run (← loadM m) "main.c").toOption | return some "no run"
     if !(r.result matches .ok _) then return some "not elaborated"
     let evs := r.record.events.toList
     if !(evs.contains (.lookup "src/d.bin" true) && evs.contains (.lookup "src/none.bin" false) &&
          evs.any (· matches .read "src/d.bin" (some _))) then return some s!"{repr evs}"
     let (ds, _) ← afterChange files fun d => IO.FS.writeFile (d ++ "/src/d.bin") ""
     return expectDiag ds "pinned.drift" "src/d.bin: the file's bytes differ",
   ioCheck "the replay reports a drift" do
     let m ← tree mainFiles
     let l ← loadM m
     let some r := (← run l "main.c").toOption | return some "no run"
     if (← replay l r.record).isSome then return some "a drift without a change"
     IO.FS.writeFile ((System.FilePath.mk m).parent.get! / "inc2/a.h") "\n"
     match ← replay l r.record with
     | some d => return if has "inc2/a.h" [d] then none else some d
     | none => return some "no drift reported"]

/-- Declaration provenance in a pinned environment (#194): a header found
through a system root is a system header, one through another root is not,
and each declaration's hash is the record's hash of the file it is in, the
digests shared by `elaborateBytes` on the recorded environment. -/
def provenance : List TestCase :=
  [ioCheck "declarations carry the record's file hashes and the roots' system context" do
     let files := [("src/main.c", "#include <s.h>\n#include <u.h>\nint in_main;\n"),
                   ("inc/s.h", "int in_sys;\n"), ("inc2/u.h", "int in_user;\n")]
     let m ← tree files (manifestText.replace "{\"name\":\"inc\",\"package\":\"inc\"}"
       "{\"name\":\"inc\",\"package\":\"inc\",\"system\":true}")
     let some r := (← run (← loadM m) "main.c").toOption | return some "no run"
     let .ok e := r.result | return some "not elaborated"
     let reads := r.record.events.toList.filterMap fun | .read p h => some (p, h) | _ => none
     let pv (n : String) := ((e.program.globals.find? (·.name == n)).map (·.declLocs.toList.map (·.provenance))).getD []
     let want (sys : Bool) (file : String) : List (Option Ast.DeclProvenance) :=
       [some { system := sys, origin := .include, sha256 := (reads.lookup file).join }]
     for (n, sys, file) in [("in_main", false, "src/main.c"), ("in_sys", true, "inc/s.h"),
                            ("in_user", false, "inc2/u.h")] do
       if (reads.lookup file).join.isNone then return some s!"{file} not read"
       if pv n != want sys file then return some s!"{n}: {repr (pv n)}"
     match elaborateBytes r.env r.source r.file with
     | .ok e' => return if e'.program == e.program then none else some "elaborateBytes differs"
     | .error _ => return some "elaborateBytes fails"]

/-- The files of the root `frontend` on the disk (#248): `writeFrontendHeaders`
writes exactly the bytes the pinned host serves, into an empty directory
only, and its digests are those of the record's reads of the root, under
any spelling of the name. -/
def frontendOnDisk : List TestCase :=
  [ioCheck "the frontend root's headers are written with the digests of the record's reads" do
     -- The compiler's headers, which the frontend's wrap, in a root after it.
     let files := [("src/main.c", "#include <stddef.h>\n#include <sub/.././float.h>\nint v;\n"),
                   ("cc/stddef.h", "typedef unsigned long size_t;\n"), ("cc/float.h", "#define FLT_RADIX 2\n")]
     let m ← tree files (manifestText.replace "{\"name\":\"frontend\"}"
       "{\"name\":\"frontend\"},{\"name\":\"cc\",\"package\":\"cc\",\"system\":true}")
     let some r := (← run (← loadM m) "main.c").toOption | return some "no run"
     if r.result.toOption.isNone then return some "not elaborated"
     let reads := r.record.events.toList.filterMap fun
       | .read p (some h) => if p.startsWith "frontend/" then some (p, h) else none
       | _ => none
     if reads.map (·.1) != ["frontend/stddef.h", "frontend/sub/.././float.h"] then
       return some s!"the reads of the root: {reads}"
     let dir := (← tempDir) / "fe"
     let .ok sums ← writeFrontendHeaders dir.toString | return some "not written"
     let names := ((← dir.readDir).map (·.fileName)).qsort (· < ·)
     if names != frontendHeaders.map (·.1) || names != (Headers.headers.map (·.1)).toArray.qsort (· < ·) then
       return some s!"the directory holds {names}"
     for (n, t) in Headers.headers do
       let b ← IO.FS.readBinFile (dir / n)
       if b != t.toUTF8 then return some s!"{n}: other bytes"
       if sums.toList.lookup n != some (Sha256.hexDigest b) then return some s!"{n}: another digest"
     for (p, h) in reads do
       let some (.frontend n) := (resolve (← loadM m).manifest #[] p).toOption | return some s!"{p}: not a frontend path"
       if sums.toList.lookup n != some h then return some s!"{p}: the record has {h}"
     match ← writeFrontendHeaders dir.toString with
     | .ok _ => return some "a nonempty directory is accepted"
     | .error e => if let some m := expectHas "error" [e] "is not empty" then return some m
     -- Concurrent writers of one directory: exactly one succeeds, the
     -- directory holds the headers alone, and no staging directory is left.
     let base ← tempDir
     for round in [0:10] do
       let d := base / s!"out{round}"
       let tasks ← (List.range 8).mapM fun _ =>
         IO.asTask (prio := .dedicated) (writeFrontendHeaders (d.toString ++ "/"))
       let mut wins := 0
       for t in tasks do
         if let .ok (.ok _) := t.get then wins := wins + 1
       if wins != 1 then return some s!"{wins} concurrent writers succeed"
       let names := ((← d.readDir).map (·.fileName)).qsort (· < ·)
       if names != frontendHeaders.map (·.1) then return some s!"the directory holds {names}"
       for (n, b) in frontendHeaders do
         if (← IO.FS.readBinFile (d / n)) != b then return some s!"{n}: other bytes"
     let left := (← base.readDir).filter fun e => (e.fileName.splitOn ".tmp-").length > 1
     return if left.isEmpty then none else some s!"staging directories left: {left.map (·.fileName)}",
   ioCheck "with minimalMath, the root serves the minimal math.h, and its headers are written so (#296)" do
     let files := [("src/main.c", "#include <math.h>\nint v;\n"), ("cc/math.h", "#define FP_NAN 0\n")]
     let text := (manifestText ",\"minimalMath\":true").replace "{\"name\":\"frontend\"}"
       "{\"name\":\"frontend\"},{\"name\":\"cc\",\"package\":\"cc\",\"system\":true}"
     let m ← tree files text
     let some r := (← run (← loadM m) "main.c").toOption | return some "no run"
     if r.result.toOption.isNone then return some "not elaborated"
     let reads := r.record.events.toList.filterMap fun
       | .read p (some h) => if p.startsWith "frontend/" then some (p, h) else none
       | _ => none
     if reads != [("frontend/math.h", Sha256.hexDigest Headers.mathMinimal.toUTF8)] then
       return some s!"the reads of the root: {reads}"
     if frontendHeadersFor false != frontendHeaders then return some "the full set is not the default"
     let dir := (← tempDir) / "fe"
     let .ok sums ← writeFrontendHeaders dir.toString (minimal := true) | return some "not written"
     if sums.toList.lookup "math.h" != some (Sha256.hexDigest Headers.mathMinimal.toUTF8) then
       return some "the written math.h has another digest"
     if (← IO.FS.readFile (dir / "math.h")) != Headers.mathMinimal then return some "math.h: other bytes"
     for (n, t) in Headers.headers do
       if n != "math.h" && (← IO.FS.readFile (dir / n)) != t then return some s!"{n}: other bytes"
     return none]

/-- Machine roots and their binding files (#252): the local binding file
next to the manifest, the roots files (`rootsFileName`) from the manifest's
directory up to the Lake workspace's root, as the root package of a
workspace writes for a dependency's manifest, the machine's roots file that
`CFRONTEND_ROOTS` names, and the refusal of a root bound nowhere or bound
to two directories. Every tree has a lakefile at its top, so no roots file
above it is looked at, and the fixture's root, `fixmach`, is no machine's;
these tests pass `CFRONTEND_ROOTS` explicitly (`loadWith`). -/
def machManifest (machine := true) : String :=
  if machine then
    manifestText.replace "{\"name\":\"frontend\"}" "{\"name\":\"frontend\"},{\"name\":\"fixmach\",\"system\":true}"
  else manifestText

def rootsDoc (b : List (String × String)) : String :=
  "{\"format\":\"cfrontend/roots\",\"version\":1,\"roots\":{" ++
    ",".intercalate (b.map fun (n, d) => s!"\"{n}\":\"{d}\"") ++ "}}"

/-- A tree for machine roots, in a fresh temporary directory `outer`: the
package directory `top` (with a lakefile), and the manifest `pkg/c/NAME`,
`pkg` being `top` or, with `dep`, the dependency `top/.lake/packages/dep`
(with a lakefile of its own), with `main.c` including `<m.h>`; the
directory `top/machine/inc` (holding `m.h`) and `top/other`. Returns the
manifest's path, `top` and `outer`, all real paths. -/
def machTree (dep := false) (name := "m.json") (machine := true) : IO (String × String × String) := do
  let outer := (← IO.FS.realPath (← tempDir)).toString
  let top := outer ++ "/top"
  let pkg := if dep then top ++ "/.lake/packages/dep" else top
  let c := pkg ++ "/c"
  for d in ["src", "inc", "inc2"] do IO.FS.createDirAll (c ++ "/" ++ d)
  IO.FS.writeFile (top ++ "/lakefile.toml") "name = \"top\"\n"
  if dep then IO.FS.writeFile (pkg ++ "/lakefile.toml") "name = \"dep\"\n"
  IO.FS.writeFile (c ++ "/" ++ name) (machManifest machine)
  IO.FS.writeFile (c ++ "/src/main.c") "#include <m.h>\nint v = M;\n"
  IO.FS.createDirAll (top ++ "/machine/inc/sub"); IO.FS.createDirAll (top ++ "/other")
  IO.FS.writeFile (top ++ "/machine/inc/m.h") "#define M 7\n"
  return (c ++ "/" ++ name, top, outer)

def rootsAt (dir : String) (b : List (String × String)) : IO Unit :=
  IO.FS.writeFile (dir ++ "/" ++ rootsFileName) (rootsDoc b)

def loadError (m : String) (env : Option String := none) : IO String := do
  match ← loadWith m none env with
  | .ok _ => return "loaded"
  | .error e => return e

/-- The record of `main.c`, elaborated, in the manifest `m`'s environment,
which must have read `fixmach/m.h`. -/
def machRecord (m : String) (env : Option String := none) : IO (Except String String) := do
  match ← loadWith m none env with
  | .error e => return .error e
  | .ok l =>
    let some r := (← run l "main.c").toOption | return .error "no run"
    let .ok _ := r.result | return .error "not elaborated"
    unless r.record.events.any (· == .read "fixmach/m.h" (some (Sha256.hexDigest "#define M 7\n".toUTF8))) do
      return .error "fixmach/m.h not read"
    return .ok r.record.render

def recordOk (r : Except String String) : Option String :=
  match r with
  | .ok _ => none
  | .error e => some e

def machineRoots : List TestCase :=
  [ioCheck "a machine root bound nowhere is refused, naming the files looked at" do
     let (m, top, outer) ← machTree
     let e ← loadError m
     return expectHas "error" [e] "the root 'fixmach' has no directory in the local binding of this machine" <|>
       expectHas "error" [e] (localBindingPath m) <|> expectHas "error" [e] s!"{top}/{rootsFileName}" <|>
       (if has s!"{outer}/{rootsFileName}" [e] then some s!"looked above the package: {e}" else none),
   ioCheck "the local binding file binds a machine root; so does the package's roots file, with the same record" do
     let (m1, top1, _) ← machTree
     IO.FS.writeFile (localBindingPath m1) (rootsDoc [("fixmach", top1 ++ "/machine/inc")])
     let (m2, top2, _) ← machTree
     rootsAt top2 [("fixmach", "machine/inc"), ("unused", "/nonexistent")]
     let .ok a ← machRecord m1 | return some "the local binding"
     match ← machRecord m2 with
     | .error e => return some s!"the roots file: {e}"
     | .ok b => return if a == b then none else some "the records differ",
   -- Finding 6: no roots file above the workspace is trusted.
   ioCheck "a roots file above the package's directory (its lakefile's) is not looked at" do
     let (m, _, outer) ← machTree
     rootsAt outer [("fixmach", "top/machine/inc")]
     let e ← loadError m
     return expectHas "error" [e] "the root 'fixmach' has no directory",
   ioCheck "a dependency's manifest is bound by the workspace root's roots file, not one above it" do
     let (m, top, outer) ← machTree (dep := true)
     rootsAt top [("fixmach", "machine/inc")]
     rootsAt outer [("fixmach", "top/other")]
     return recordOk (← machRecord m),
   ioCheck "CFRONTEND_ROOTS names the machine's roots file, after the workspace's; a missing one is refused" do
     let (m, top, outer) ← machTree
     IO.FS.createDirAll (outer ++ "/conf")
     IO.FS.writeFile (outer ++ "/conf/roots.json") (rootsDoc [("fixmach", "../top/machine/inc")])
     if let some e := recordOk (← machRecord m (some (outer ++ "/conf/roots.json"))) then return some e
     if (← loadError m (some "")) == "loaded" then return some "an empty CFRONTEND_ROOTS binds"
     let e ← loadError m (some (outer ++ "/conf/none.json"))
     if let some f := expectHas "error" [e] s!"{outer}/conf/none.json: the roots file that CFRONTEND_ROOTS names does not exist" then
       return some f
     rootsAt top [("fixmach", "other")]
     let e ← loadError m (some (outer ++ "/conf/roots.json"))
     return expectHas "error" [e] "the binding of the root 'fixmach' is ambiguous",
   -- Finding 1: the search starts from the manifest's real directory.
   ioCheck "a manifest opened through a symbolic link and .. finds its package's roots file" do
     let (m, top, outer) ← machTree
     rootsAt top [("fixmach", "machine/inc")]
     IO.FS.createDirAll (outer ++ "/x")
     discard <| IO.Process.run { cmd := "ln", args := #["-s", top ++ "/c/src", outer ++ "/x/link"] }
     let _ := m
     return recordOk (← machRecord (outer ++ "/x/link/../m.json")),
   -- Finding 2: lookups use the bound directory's real path.
   ioCheck "a machine root is looked up in its directory's real path" do
     let (m, top, _) ← machTree
     discard <| IO.Process.run { cmd := "ln", args := #["-s", top ++ "/machine/inc/sub", top ++ "/lnk"] }
     rootsAt top [("fixmach", "lnk/..")]
     match ← loadWith m none none with
     | .error e => return some e
     | .ok l =>
       if (l.dirs.find? (·.1 == "fixmach")).map (·.2) != some (top ++ "/machine/inc") then
         return some s!"the lookup directory is {repr (l.dirs.find? (·.1 == "fixmach"))}"
       return recordOk (← machRecord m),
   ioCheck "binding files that agree on a real directory, spelled differently, are accepted" do
     let (m, top, _) ← machTree
     IO.FS.writeFile (localBindingPath m) (rootsDoc [("fixmach", top ++ "/other/../machine/inc/")])
     rootsAt top [("fixmach", "machine/inc")]
     return recordOk (← machRecord m),
   ioCheck "binding files that disagree are an ambiguous binding, naming both" do
     let (m, top, _) ← machTree
     let c := top ++ "/c"
     rootsAt c [("fixmach", "../machine/inc")]
     rootsAt top [("fixmach", "other")]
     let e ← loadError m
     return expectHas "error" [e] "the binding of the root 'fixmach' is ambiguous" <|>
       expectHas "error" [e] s!"{c}/{rootsFileName} binds it to '{c}/../machine/inc' ({top}/machine/inc)" <|>
       expectHas "error" [e] s!"{top}/{rootsFileName} to '{top}/other' ({top}/other)",
   -- Finding 3: a directory that does not resolve is an error, not a lexical match.
   ioCheck "a bound directory that cannot be resolved is refused, naming the file and the directory" do
     let (m, top, _) ← machTree
     rootsAt (top ++ "/c") [("fixmach", "../machine/inc")]
     rootsAt top [("fixmach", "missing/../machine/inc")]
     let e ← loadError m
     return expectHas "error" [e] s!"{top}/{rootsFileName}: the directory '{top}/missing/../machine/inc' of the root 'fixmach' cannot be resolved",
   -- Finding 4: the local binding file of a manifest named cfrontend-roots.json is read once.
   ioCheck "the local binding file of a manifest named cfrontend-roots.json is read once, as the local binding" do
     let (m, top, _) ← machTree (name := "cfrontend-roots.json")
     let cwd := (← IO.currentDir).toString
     -- The directory relative to the current directory, which differs
     -- from the same text relative to the file's directory.
     let ups := String.join ((cwd.splitOn "/").filter (!·.isEmpty) |>.map fun _ => "../")
     IO.FS.writeFile (localBindingPath m) (rootsDoc [("fixmach", ups ++ ((top ++ "/machine/inc").drop 1).toString)])
     return recordOk (← machRecord m),
   -- Finding 5: the roots files are not read for a manifest without machine roots.
   ioCheck "a manifest without machine roots does not read the roots files" do
     let (m, top, _) ← machTree (machine := false)
     IO.FS.writeFile (top ++ "/" ++ rootsFileName) "not json"
     let e ← loadError m (some "/nonexistent/roots.json")
     return if e == "loaded" then none else some e,
   ioCheck "a malformed roots file is refused, naming it" do
     let (m, top, _) ← machTree
     IO.FS.writeFile (top ++ "/" ++ rootsFileName) "{\"format\":\"cfrontend/roots\",\"version\":2,\"roots\":{}}"
     let e ← loadError m
     return expectHas "error" [e] s!"{top}/{rootsFileName}: unsupported local binding version",
   -- Finding 7: only a regular file of bounded size is read.
   ioCheck "a roots file that is a FIFO, or larger than the bound, is refused without reading it" do
     let (m, top, _) ← machTree
     discard <| IO.Process.run { cmd := "mkfifo", args := #[top ++ "/" ++ rootsFileName] }
     let e ← loadError m
     if let some f := expectHas "error" [e] s!"{top}/{rootsFileName}: the binding file is not a regular file" then
       return some f
     IO.FS.removeFile (top ++ "/" ++ rootsFileName)
     IO.FS.writeFile (top ++ "/" ++ rootsFileName) ("{\"format\":\"cfrontend/roots\",\"version\":1,\"roots\":{}}" ++
       String.ofList (List.replicate maxBindingBytes ' '))
     let e ← loadError m
     return expectHas "error" [e] s!"{top}/{rootsFileName}: the binding file is larger than {maxBindingBytes} bytes"]

/-- Inline units (#220, `runInline`): the given bytes under a logical name
in a root, which the record does not read; a quoted include searches the
name's directory; and the equivalence check (`checkRun`), which a
recorded environment that does not reproduce the run fails. -/
def inline : List TestCase :=
  let src := "#include \"local.h\"\n#include <a.h>\nconst char *f = __FILE__;\nint w = LOCAL;\n"
  [ioCheck "an inline unit: its logical name, no read of it, quoted includes in its directory" do
     let m ← tree mainFiles
     let l ← loadM m
     let .ok r ← runInline l "src/u.c" src.toUTF8 | return some "no run"
     let .ok e := r.result | return some "not elaborated"
     let strs := e.program.strings.toList.map fun s => String.ofList (s.units.toList.dropLast.map Char.ofNat)
     let evs := r.record.events.toList
     if !strs.contains "src/u.c" then return some s!"__FILE__: {strs}"
     if r.record.main != "src/u.c" then return some s!"main: {r.record.main}"
     if evs.any (·.path == "src/u.c") then return some "the record observes the inline unit"
     if !(evs.any (· matches .read "src/local.h" (some _))) then return some s!"no read of src/local.h: {repr evs}"
     if r.env.files.contains "src/u.c" then return some "the environment has the inline unit"
     match ← checkRun r "rec.json" "update" (some r.record) with
     | .ok (e', _) => return if e'.program == e.program then none else some "checkRun changed the program"
     | .error ds => return some s!"{ds.toList.map (·.render)}",
   ioCheck "a file on the disk at an inline unit's name changes nothing the unit does not look up" do
     let m ← tree mainFiles
     let .ok r1 ← runInline (← loadM m) "src/u.c" src.toUTF8 | return some "no run"
     IO.FS.writeFile ((System.FilePath.mk m).parent.get! / "src/u.c") "int other;\n"
     let .ok r2 ← runInline (← loadM m) "src/u.c" src.toUTF8 | return some "no run"
     if r1.record != r2.record then return some s!"the records differ: {repr r2.record.events}"
     if r2.env.files.contains "src/u.c" then return some "the environment has the disk file"
     return none,
   ioCheck "__TIMESTAMP__ in an inline unit, with the manifest's timestamp, passes the equivalence check" do
     let m ← tree mainFiles (manifestText ",\"timestamp\":\"\\\"Mon Jan  1 00:00:00 2024\\\"\"")
     let l ← loadM m
     if l.manifest.timestamp == InternalCpp.unknownTimestamp then return some "the manifest's timestamp is not set"
     let .ok r ← runInline l "src/u.c" "const char *t = __TIMESTAMP__;\n#include \"local.h\"\n".toUTF8 | return some "no run"
     match ← checkRun r "rec.json" "update" (some r.record) with
     | .ok _ => return none
     | .error ds => return some s!"{ds.toList.map (·.render)}",
   ioCheck "an inline unit's record is apart from the primary files' records" do
     return if inlineRecordPath "c/m.json" "src/u.c" != recordPath "c/m.json" "u.c" &&
         inlineRecordPath "c/m.json" "src/u.c" == "c/m.inline-records/src/u.c.json" then none
       else some (inlineRecordPath "c/m.json" "src/u.c"),
   ioCheck "an inline unit's name must be in a root other than frontend" do
     let l ← loadM (← tree mainFiles)
     let a ← runInline l "nowhere/u.c" "int x;".toUTF8
     let b ← runInline l "frontend/u.c" "int x;".toUTF8
     match a, b with
     | .error ea, .error eb =>
       return if has "is in no root" [ea] && has "cannot be in the root 'frontend'" [eb] then none else some s!"{ea}; {eb}"
     | _, _ => return some "accepted",
   ioCheck "the equivalence check fails on a recorded environment that does not reproduce the run" do
     let m ← tree mainFiles
     let l ← loadM m
     let .ok r ← runInline l "src/u.c" src.toUTF8 | return some "no run"
     let .ok r2 ← run l "main.c" | return some "no run of main.c"
     -- The header changed in the recorded environment: another program.
     let files := r.env.files.alter "src/local.h" (·.map ({ · with contents := "#define LOCAL 4\n".toUTF8 }))
     let ds1 ← checkRun { r with env := { r.env with files } } "rec.json" "update" (some r.record)
     -- The recorded environment without the header: elaborateBytes fails.
     let ds2 ← checkRun { r2 with env := { r2.env with files := r2.env.files.erase "src/local.h" } } "rec.json" "update" (some r2.record)
     match ds1, ds2 with
     | .error a, .error b =>
       let xs := (a ++ b).toList.map fun d => d.id ++ ": " ++ d.message
       return (expectDiag xs "pinned.equivalence" "internal error: elaborateBytes on the recorded environment of 'src/u.c' gives another program").orElse fun _ =>
         expectDiag xs "pinned.equivalence" "internal error: elaborateBytes on the recorded environment of 'src/main.c' fails"
     | _, _ => return some "the check accepts a recorded environment that does not reproduce the run",
   -- #276: the encoding wrote an enum's compatible type and a string's
   -- element type by their carrier's name, so that a `bits` kind of
   -- another width compared equal.
   checkEq "programs that differ only in the width of an enum's compatible type or a string's element type differ"
     (match elaborate (Env.x86_64LinuxGlibc #[]) "enum E { A = 0x100000000 }; const char *s = \"x\";" with
      | .ok a =>
        let p := a.program
        let en (k : IntKind) : Ast.Program := { p with enums := p.enums.map ({ · with compatible := k }) }
        let st (k : IntKind) : Ast.Program := { p with strings := p.strings.map ({ · with elem := k }) }
        [p.enums.map (·.compatible) == #[.ulong], p.strings.size == 1, sameProgram p p,
         !sameProgram p (en (.bits false 40)), !sameProgram (en (.bits false 40)) (en (.bits false 41)),
         sameProgram (en (.bits false 40)) (en (.bits false 40)),
         !sameProgram (st (.bits true 7)) (st (.bits true 6)),
         !sameElaborated a { a with program := en (.bits false 40) },
         -- Builtin types without a C spelling, which the encoding cannot tell apart.
         let bi (k : IntKind) : Ast.Program :=
           { p with builtins := #[{ name := "__b", params := #[.typed (.int k)], result := .common }] }
         !sameProgram (bi (.bits false 40)) (bi (.bits false 41)) && sameProgram (bi (.bits false 40)) (bi (.bits false 40))]
      | .error _ => [])
     (List.replicate 9 true),
   ioCheck "the equivalence check fails on a run whose enum's compatible type differs only in its width" do
     let l ← loadM (← tree mainFiles)
     let .ok r ← runInline l "src/u.c" "enum E : unsigned long { A };\n".toUTF8 | return some "no run"
     let .ok e := r.result | return some "not elaborated"
     if (e.program.enums.map (·.compatible)) != #[.ulong] then return some "not one enum of unsigned long"
     -- The recorded result has the type of a 40-bit bit-field, whose
     -- carrier is `unsigned long`: `elaborateBytes` does not reproduce it.
     let p := { e.program with enums := e.program.enums.map ({ · with compatible := .bits false 40 }) }
     match ← checkRun { r with result := .ok { e with program := p } } "rec.json" "update" (some r.record) with
     | .error ds =>
       return expectDiag (ds.toList.map fun d => d.id ++ ": " ++ d.message) "pinned.equivalence"
         "internal error: elaborateBytes on the recorded environment of 'src/u.c' gives another program"
     | .ok _ => return some "the check accepts a program of another width"]

/-! ## The predefined-macro set (#279) -/

/-- The name of the macro of a `#define` or `#undef` line. -/
def defName (line : String) : String :=
  let rest := if line.startsWith "#undef " then (line.drop "#undef ".length).toString
    else (line.drop "#define ".length).toString
  String.ofList (rest.toList.takeWhile fun c => c != ' ' && c != '(')

/-- The body of an object-like macro's line, or none for a function-like one. -/
def objBody? (line : String) : Option String :=
  let n := defName line
  let rest := (line.drop ("#define ".length + n.length)).toString
  if rest.startsWith "(" then none else some (rest.trimAscii.toString)

/-- An integer constant that `#if` can compare: `0x7f`, `64`, `201710L`,
`0U`, `(-125)`. -/
def intBody (b : String) : Bool :=
  let b := if b.startsWith "(" && b.endsWith ")" then (b.drop 1 |>.dropEnd 1).toString else b
  let b := if b.startsWith "-" then (b.drop 1).toString else b
  let digits := if b.startsWith "0x" then (b.drop 2).toString else b
  let core := String.ofList (digits.toList.takeWhile fun c => c.isDigit || (b.startsWith "0x" && "abcdef".contains c))
  let suffix := (digits.drop core.length).toString
  !core.isEmpty && suffix.toList.all fun c => c == 'U' || c == 'L' || c == 'u' || c == 'l'

def lines (s : String) : List String := (s.splitOn "\n").filter (!·.isEmpty)

/-- A unit that tests the set `set` (`Manifest.predefines`) with the
preprocessor: every macro of a `#define` line is defined, every object-like
one with an integer value has it (`#if`), with `bump` adding to the value
of `__CHAR_BIT__` (a mutation the unit must catch); no name of an `#undef`
line, and none of `absent`, is defined; and then `extra`. -/
def testUnit (set : String) (absent : List String) (bump : Nat := 0) (extra := "") : String := Id.run do
  let mut out := ""
  for line in lines set do
    let n := defName line
    if line.startsWith "#undef " then
      out := out ++ s!"#ifdef {n}\n#error \"{n} is defined\"\n#endif\n"
      continue
    out := out ++ s!"#ifndef {n}\n#error \"{n} is not defined\"\n#endif\n"
    if let some b := objBody? line then
      if intBody b then
        let b := if n == "__CHAR_BIT__" then s!"({b} + {bump})" else b
        out := out ++ s!"#if ({n}) != ({b})\n#error \"{n} differs\"\n#endif\n"
  for n in absent do
    out := out ++ s!"#ifdef {n}\n#error \"{n} is defined\"\n#endif\n"
  return out ++ extra ++ "int predefines_checked;\n"

/-- The number of `#if` value tests in a unit of `testUnit`. -/
def valueTests (unit : String) : Nat := (unit.splitOn "#if (").length - 1

/-- A manifest with every option that changes the set: another target and
dialect, two rejected features, and `-D` and `-U` options: one redefines a
predefined macro and one removes one, `X` is defined, removed and defined
again, `Y` defined and removed, and `-U__STDC__` removes a macro that a C
compiler keeps under `-undef`. -/
def optionsManifest : String :=
  ((manifestText (",\"reject\":[\"vla\",\"int128\"],\"macros\":[{\"define\":\"FOO=3\"}," ++
      "{\"define\":\"BAR(x)=x+1\"},{\"undef\":\"__linux__\"},{\"define\":\"__GNUC__=9\"},{\"define\":\"ONE\"}," ++
      "{\"define\":\"X=1\"},{\"undef\":\"X\"},{\"define\":\"X=2\"},{\"define\":\"Y=1\"},{\"undef\":\"Y\"}," ++
      "{\"undef\":\"__STDC__\"}]")).replace
    "\"target\":\"x86_64-linux\",\"dialect\":\"gnu23\"" "\"target\":\"aarch64-linux\",\"dialect\":\"c11\"")

/-- A gnu23 manifest that overrides one `#embed` result macro and removes
another. -/
def embedManifest : String :=
  manifestText ",\"macros\":[{\"define\":\"__STDC_EMBED_FOUND__=7\"},{\"undef\":\"__STDC_EMBED_EMPTY__\"}]"

/-- A manifest with names that are spelled with universal character
names. (Each valid in an identifier: one that is not, such as `\u000A`, is
an error in a `-D`, as in GCC 14, #600.) -/
def ucnManifest : String :=
  manifestText ",\"macros\":[{\"define\":\"A\\\\u00C0B=7\"},{\"define\":\"F(\\\\u00e9)=\\\\u00e9+1\"},{\"define\":\"G\\\\U0001F600=5\"}]"

/-- The set of a manifest text. -/
def setOf (text : String) : Except String String := do (← Manifest.parse text).predefines

/-- Elaborate `testUnit` of the set of the manifest `text` in a pinned tree
of it: none when it elaborates and its record has the set's digest, and a
unit testing a wrong value does not elaborate. -/
def unitPasses (text : String) (absent : List String) (extra := "") : IO (Option String) := do
  let .ok set := setOf text | return some "no set"
  let unit := testUnit set absent (extra := extra)
  if valueTests unit < 100 then return some s!"only {valueTests unit} value tests"
  let m ← tree [("src/main.c", unit)] text
  let l ← loadM m
  let .ok r ← run l "main.c" | return some "no run"
  match r.result with
  | .error ds => return some s!"{ds.toList.map (·.render)}"
  | .ok _ =>
    let d := Sha256.hexDigest set.toUTF8
    if r.record.predefines != some d then return some s!"the record's digest {r.record.predefines}, not {d}"
    if l.manifest.predefinesDigest.toOption != some d then return some "Manifest.predefinesDigest"
    -- A unit with a wrong value fails.
    let m' ← tree [("src/main.c", testUnit set absent (bump := 1) (extra := extra))] text
    let .ok r' ← run (← loadM m') "main.c" | return some "no run of the mutated unit"
    match r'.result with
    | .ok _ => return some "a unit testing a wrong value of __CHAR_BIT__ elaborates"
    | .error ds =>
      return if ds.any (has "__CHAR_BIT__ differs" [·.message]) then none
        else some s!"the mutated unit: {ds.toList.map (·.render)}"

/-- The set of `text`, included as a header by the frontend's own
preprocessor with no predefined macros and no options, gives the same
macro table as the environment's (the same names, and the same
definitions by `sameDefinition`). -/
def rereads (text : String) : Option String := Id.run do
  let some m := (Manifest.parse text).toOption | return some "no manifest"
  let .ok set := m.predefines | return some "no set"
  let env := m.env.addTextFile "/hdr/predefines.h" set
  let .ok ours := InternalCpp.initialMacros m.env | return some "no table"
  let .ok back := InternalCpp.macroTable env [] #[] "#include \"/hdr/predefines.h\"\n" | return some "the header does not read"
  if ours.map (·.name) != back.map (·.name) then
    return some s!"other names: {(back.map (·.name)).toList.filter (!(ours.map (·.name)).contains ·)}, {(ours.map (·.name)).toList.filter (!(back.map (·.name)).contains ·)}"
  for (a, b) in ours.zip back do
    unless InternalCpp.sameDefinition (ω := Unit) a b do return some s!"{a.name} reads back otherwise"
  return none

def predefinesTests : List TestCase :=
  [ioCheck "the predefined set: sorted #define lines, then the absent standard macros' #undef lines, stable, that of the preprocessor's inputs" do
     let .ok a := setOf manifestText | return some "no set"
     let .ok b := setOf manifestText | return some "no set"
     if a != b then return some "two calls differ"
     if !a.endsWith "\n" then return some "no final line break"
     let ls := lines a
     let defs := ls.filter (·.startsWith "#define ")
     let undefs := ls.filter (·.startsWith "#undef ")
     if ls != defs ++ undefs then return some "not the #define lines, then the #undef lines"
     let sorted (xs : List String) := (xs.zip xs.tail).all fun (x, y) => x < y
     if !sorted (defs.map defName) || !sorted (undefs.map defName) then return some "not sorted by name, or a name twice"
     -- An independent derivation: the predefined list, the C23 #embed
     -- macros (gnu23 has #embed) and __building_module; the standard
     -- names it lacks.
     let some m := (Manifest.parse manifestText).toOption | return some "no manifest"
     let want := (m.env.predefined.map MacroDef.toDirective) ++
       ["#define __STDC_EMBED_NOT_FOUND__ 0", "#define __STDC_EMBED_FOUND__ 1",
        "#define __STDC_EMBED_EMPTY__ 2", "#define __building_module(X) 0"]
     let extra := defs.filter (!want.contains ·)
     let missing := want.filter (!defs.contains ·)
     if !extra.isEmpty || !missing.isEmpty then return some s!"extra {extra}, missing {missing}"
     if defs.length != want.length then return some "a macro twice"
     let wantU := InternalCpp.standardMacroNames.filter fun n => !(defs.map defName).contains n
     if (undefs.map defName).toArray.qsort (· < ·) != wantU.toArray.qsort (· < ·) then return some s!"#undef lines {undefs}"
     if !undefs.contains "#undef __STDC_NO_VLA__" then return some "no #undef __STDC_NO_VLA__"
     return none,
   ioCheck "the predefined set is the one the preprocessor uses: a unit #if-testing it elaborates, and the record has its digest" do
     unitPasses manifestText ["__OPTIMIZE__", "__clang__", "__STRICT_ANSI__", "__FILE__X"],
   ioCheck "the manifest's options are honoured in the predefined set, in order, and its function-like macros expand" do
     let .ok d := setOf manifestText | return some "no set"
     let .ok o := setOf optionsManifest | return some "no set"
     let ls := lines o
     for l in ["#define FOO 3", "#define BAR(x) x+1", "#define __GNUC__ 9", "#define ONE 1", "#define X 2",
         "#define __STDC_NO_VLA__ 1", "#define __STRICT_ANSI__ 1", "#define __aarch64__ 1",
         "#define __STDC_VERSION__ 201112L", "#define __CHAR_UNSIGNED__ 1", "#undef Y", "#undef __STDC__",
         "#undef __linux__"] do
       if !ls.contains l then return some s!"no '{l}'"
     for n in ["__linux__", "__SIZEOF_INT128__", "__STDC_EMBED_FOUND__", "__x86_64__", "Y", "__STDC__"] do
       if ls.any (fun l => l.startsWith "#define " && defName l == n) then return some s!"{n} is defined"
     if (lines d).contains "#define __GNUC__ 9" || !(lines d).any (defName · == "__linux__") then
       return some "the default set"
     unitPasses optionsManifest ["__SIZEOF_INT128__", "__STDC_EMBED_FOUND__", "__x86_64__"]
       (extra := "#if BAR(2) != 3 || BAR(BAR(1)) != 3 || X != 2\n#error \"BAR or X\"\n#endif\n" ++
         "_Static_assert(BAR(40) == 41, \"BAR\");\n"),
   ioCheck "an #embed result macro overridden and removed by the manifest, in a dialect with #embed" do
     let .ok e := setOf embedManifest | return some "no set"
     let ls := lines e
     for l in ["#define __STDC_EMBED_FOUND__ 7", "#define __STDC_EMBED_NOT_FOUND__ 0", "#undef __STDC_EMBED_EMPTY__"] do
       if !ls.contains l then return some s!"no '{l}'"
     unitPasses embedManifest [] (extra := "#if __STDC_EMBED_FOUND__ != 7\n#error\n#endif\n"),
   ioCheck "names spelled with universal character names are written so, and expand" do
     let .ok u := setOf ucnManifest | return some "no set"
     let ls := lines u
     for l in ["#define A\\u00c0B 7", "#define F(\\u00e9) \\u00e9+1", "#define G\\U0001f600 5"] do
       if !ls.contains l then return some s!"no '{l}' in {ls.filter (!·.startsWith "#define __")}"
     unitPasses ucnManifest [] (extra := "#if F(1) != 2 || G\\U0001F600 != 5\n#error\n#endif\n"),
   ioCheck "the set read back by the frontend from a header gives the same macro table" do
     for t in [manifestText, optionsManifest, embedManifest, ucnManifest,
         (manifestText).replace "\"dialect\":\"gnu23\"" "\"dialect\":\"c99\""] do
       if let some e := rereads t then return some e
     return none,
   ioCheck "a set that does not read back the same is refused: a trigraph in a dialect with trigraphs, a final backslash" do
     let tri := (manifestText ",\"macros\":[{\"define\":\"TRI=\\\"??=\\\"\"}]").replace "\"dialect\":\"gnu23\"" "\"dialect\":\"c11\""
     let triGnu := (manifestText ",\"macros\":[{\"define\":\"TRI=\\\"??=\\\"\"}]").replace "\"dialect\":\"gnu23\"" "\"dialect\":\"gnu11\""
     let bs := manifestText ",\"macros\":[{\"define\":\"X=a\\\\\"}]"
     match setOf tri, setOf bs, setOf triGnu with
     | .error a, .error b, .ok g =>
       if !has "cannot be written as directives that read back the same: TRI" [a] then return some a
       if !has "read back the same: X" [b] then return some b
       if !(lines g).contains "#define TRI \"??=\"" then return some "gnu11 (no trigraphs)"
       -- The unit is refused (pinned.predefines), and so is its record.
       let m ← tree [("src/main.c", "int x;\n")] tri
       let .ok r ← run (← loadM m) "main.c" | return some "no run"
       if r.record.predefines.isSome then return some "a digest of a set that cannot be written"
       let c ← checked (← loadM m) "main.c" (some r.record)
       let .error ds := c | return some "a unit whose set cannot be written is accepted"
       return expectDiag (ds.toList.map fun d => d.id ++ ": " ++ d.message) "pinned.predefines"
         "the predefined macros of the manifest cannot be pinned"
     | _, _, _ => return some "accepted",
   ioCheck "a manifest whose -D the preprocessor refuses has no set, and its units report the preprocessor's error" do
     let bad := manifestText ",\"macros\":[{\"define\":\"BAD(x=3\"}]"
     let .error e := setOf bad | return some "a set for a malformed -D"
     if !has "cpp.macro-params" [e] then return some e
     let m ← tree [("src/main.c", "int x;\n")] bad
     let .ok r ← run (← loadM m) "main.c" | return some "no run"
     match ← checked (← loadM m) "main.c" (some r.record) with
     | .error ds =>
       let xs := ds.toList.map fun d => d.id ++ ": " ++ d.message
       if has "pinned.predefines" xs then return some s!"{xs}"
       return expectHas "diagnostics" xs "cpp.macro-params"
     | .ok _ => return some "accepted",
   ioCheck "the record keeps the set's digest; a record without it (before #279) is read and accepted; another digest is a drift" do
     let m ← tree mainFiles
     let l ← loadM m
     let .ok r ← run l "main.c" | return some "no run"
     let some d := r.record.predefines | return some "no digest in the record"
     if !has s!"\"predefines\":\"{d}\"" [r.record.render] then return some "not rendered"
     if (Record.parse r.record.render).toOption != some r.record then return some "no round trip"
     let old := { r.record with predefines := none }
     if has "predefines" [old.render] then return some "an old record renders the member"
     if (Record.parse old.render).toOption != some old then return some "an old record does not round-trip"
     if (old.firstDifference r.record).isSome then return some "an old record is not accepted"
     if (← replay l old).isSome then return some "an old record does not replay"
     if (← replay l r.record).isSome then return some "the record does not replay"
     let other := { r.record with predefines := some "00" }
     let some why := other.firstDifference r.record | return some "another digest is accepted"
     if !has "the predefined macros differ" [why] then return some why
     let some why ← replay l other | return some "another digest replays"
     if !has "the predefined macros differ" [why] then return some why
     match ← checked l "main.c" (some other) with
     | .error ds => return expectDiag (ds.toList.map fun d => d.id ++ ": " ++ d.message) "pinned.drift" "the predefined macros differ"
     | .ok _ => return some "checked accepts another digest",
   checkEq "a record's digest must be a string"
     ((Record.parse "{\"format\":\"cfrontend/record\",\"version\":1,\"manifest\":\"m\",\"main\":\"src/f.c\",\"predefines\":1,\"events\":[]}").toOption.isNone)
     true]

/-- #330: the answers of the feature queries are pinned. A manifest that
rejects atomics and removes GCC's atomics macros with `-U` has the same
predefined-macro set as before #330, so only the record's digest of the
feature-query table tells a record of then, made with
`__has_extension(c_atomic)` 1, from one of now. -/
def queriesTests : List TestCase :=
  let gccAtomics := ["BOOL", "CHAR", "CHAR16_T", "CHAR32_T", "WCHAR_T", "SHORT", "INT", "LONG",
    "LLONG", "POINTER"].map (s!"__GCC_ATOMIC_{·}_LOCK_FREE") ++ ["__GCC_ATOMIC_TEST_AND_SET_TRUEVAL"] ++
    ["1", "2", "4", "8"].map (s!"__GCC_HAVE_SYNC_COMPARE_AND_SWAP_{·}")
  let undefs := ",".intercalate (gccAtomics.map fun n => s!"\{\"undef\":\"{n}\"}")
  let rejecting := manifestText s!",\"reject\":[\"atomics\"],\"macros\":[{undefs}]"
  let plain := manifestText s!",\"macros\":[{undefs}]"
  let src := [("src/main.c", "int v = __has_extension(c_atomic);\n")]
  [ ioCheck "the record keeps the feature queries' digest, and it follows the profile" do
      let l ← loadM (← tree src rejecting)
      let .ok r ← run l "main.c" | return some "no run"
      let some q := r.record.queries | return some "no digest in the record"
      if !has s!"\"queries\":\"{q}\"" [r.record.render] then return some "not rendered"
      if (Record.parse r.record.render).toOption != some r.record then return some "no round trip"
      if q != l.manifest.env.featureQueriesDigest then return some "not the table's digest"
      if q == l.manifest.env.legacyFeatureQueriesDigest then return some "the profile does not change the table"
      if !has "__has_extension(c_atomic) 0\n" [l.manifest.env.featureQueries] then
        return some l.manifest.env.featureQueries
      let lp ← loadM (← tree src plain)
      if !has "__has_extension(c_atomic) 1\n" [lp.manifest.env.featureQueries] then
        return some lp.manifest.env.featureQueries
      if lp.manifest.env.featureQueriesDigest != lp.manifest.env.legacyFeatureQueriesDigest then
        return some "the table changed without the profile"
      return none,
    ioCheck "a record from before #330 of a manifest that rejects atomics, with the same predefined macros, is a drift" do
      let l ← loadM (← tree src rejecting)
      let .ok r ← run l "main.c" | return some "no run"
      -- The ordinary macro set is that of before #330: the manifest removes
      -- every macro #330 stopped defining.
      let some set := l.manifest.predefines.toOption | return some "no set"
      if has "#define __GCC_ATOMIC_" [set] || has "#define __GCC_HAVE_SYNC_" [set] then return some "GCC's atomics macros in the set"
      let old := { r.record with queries := none }
      if has "queries" [old.render] then return some "an old record renders the member"
      if (Record.parse old.render).toOption != some old then return some "an old record does not round-trip"
      let some why := old.firstDifference r.record (some r.env.legacyFeatureQueriesDigest)
        | return some "an old record is accepted"
      if !has "the answers of the feature queries" [why] then return some why
      let some why ← replay l old | return some "an old record replays"
      if !has "the answers of the feature queries" [why] then return some why
      if (← replay l r.record).isSome then return some "the record does not replay"
      match ← checked l "main.c" (some old) with
      | .error ds =>
        let xs := ds.toList.map fun d => d.id ++ ": " ++ d.message
        return expectDiag xs "pinned.drift" "the answers of the feature queries"
      | .ok _ => return some "checked accepts an old record",
    ioCheck "a record from before #330 without the profile is accepted" do
      let l ← loadM (← tree src plain)
      let .ok r ← run l "main.c" | return some "no run"
      let old := { r.record with queries := none }
      if (old.firstDifference r.record (some r.env.legacyFeatureQueriesDigest)).isSome then
        return some "an old record is not accepted"
      if (← replay l old).isSome then return some "an old record does not replay"
      match ← checked l "main.c" (some old) with
      | .ok _ => return none
      | .error ds => return some s!"{ds.toList.map (·.message)}",
    ioCheck "another digest of the feature queries is a drift" do
      let l ← loadM (← tree src plain)
      let .ok r ← run l "main.c" | return some "no run"
      let other := { r.record with queries := some "00" }
      let some why := other.firstDifference r.record | return some "another digest is accepted"
      if !has "the answers of the feature queries" [why] then return some why
      let some why ← replay l other | return some "another digest replays"
      if !has "the answers of the feature queries" [why] then return some why
      return none,
    -- The features header is skipped when included: the answers stay the
    -- profile's.
    ioCheck "an #include of the features header keeps the profile's answer" do
      let l ← loadM (← tree [("src/main.c", "#include <__lean_cfront_features.h>\n#if __has_extension(c_atomic)\n#error the header's answer\n#endif\nint v;\n")] rejecting)
      let .ok r ← run l "main.c" | return some "no run"
      match r.result with
      | .ok _ => return none
      | .error ds => return some s!"{ds.toList.map (·.message)}",
    checkEq "a record's feature-query digest must be a string"
      ((Record.parse "{\"format\":\"cfrontend/record\",\"version\":1,\"manifest\":\"m\",\"main\":\"src/f.c\",\"queries\":1,\"events\":[]}").toOption.isNone)
      true]

def cleanup : TestCase :=
  ioCheck "the temporary directories are removed" do
    for d in ← madeDirs.get do IO.FS.removeDirAll d
    madeDirs.set #[]
    return none

def suites : List (String × List TestCase) :=
  [("pinned environments", manifests ++ paths ++ runs ++ provenance ++ frontendOnDisk ++ machineRoots ++ inline ++ predefinesTests ++ queriesTests ++ [cleanup])]

end LeanCFrontendTests.PinnedTests
