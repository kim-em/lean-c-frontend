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
     ((Manifest.parse (manifestText ",\"elementwiseBuiltins\":1")).toOption.isNone)]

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

/-- Machine roots and their binding files (#252): the local binding file
next to the manifest, a roots file (`rootsFileName`) in a directory above
it, as the root package of a Lake workspace writes for a dependency's
manifest, and the refusal of a root bound nowhere or bound to two
directories. -/
def usrManifest : String :=
  manifestText.replace "{\"name\":\"frontend\"}" "{\"name\":\"frontend\"},{\"name\":\"usr\",\"system\":true}"

def rootsDoc (b : List (String × String)) : String :=
  "{\"format\":\"cfrontend/roots\",\"version\":1,\"roots\":{" ++
    ",".intercalate (b.map fun (n, d) => s!"\"{n}\":\"{d}\"") ++ "}}"

/-- A tree whose manifest has the machine root `usr`, with `main.c`
including `<m.h>`, and the directory `machine/inc` (holding `m.h`) and
`other` beside `c/`: the manifest's path and the tree's directory. -/
def usrTree : IO (String × String) := do
  let m ← tree [("src/main.c", "#include <m.h>\nint v = M;\n")] usrManifest
  let root := ((System.FilePath.mk m).parent.get!.parent.get!).toString
  IO.FS.createDirAll (root ++ "/machine/inc"); IO.FS.createDirAll (root ++ "/other")
  IO.FS.writeFile (root ++ "/machine/inc/m.h") "#define M 7\n"
  return (m, root)

def loadError (m : String) : IO String := do
  match ← load m none with
  | .ok _ => return "loaded"
  | .error e => return e

/-- The record of `main.c`, elaborated, in the manifest `m`'s environment. -/
def usrRecord (m : String) : IO (Except String String) := do
  match ← load m none with
  | .error e => return .error e
  | .ok l =>
    let some r := (← run l "main.c").toOption | return .error "no run"
    let .ok _ := r.result | return .error "not elaborated"
    unless r.record.events.any (· == .read "usr/m.h" (some (Sha256.hexDigest "#define M 7\n".toUTF8))) do
      return .error "usr/m.h not read"
    return .ok r.record.render

def machineRoots : List TestCase :=
  [ioCheck "a machine root bound nowhere is refused, naming the files looked for" do
     let (m, _) ← usrTree
     let e ← loadError m
     return expectHas "error" [e] "the root 'usr' has no directory in the local binding of this machine" <|>
       expectHas "error" [e] (localBindingPath m) <|> expectHas "error" [e] rootsFileName,
   ioCheck "the local binding file binds a machine root; so does a roots file above the manifest, with the same record" do
     let (m1, r1) ← usrTree
     IO.FS.writeFile (localBindingPath m1) (rootsDoc [("usr", r1 ++ "/machine/inc")])
     -- The root package's roots file, two directories up, relative to its own.
     let (m2, r2) ← usrTree
     IO.FS.writeFile (r2 ++ "/" ++ rootsFileName) (rootsDoc [("usr", "machine/inc"), ("unused", "/nonexistent")])
     let .ok a ← usrRecord m1 | return some "the local binding"
     match ← usrRecord m2 with
     | .error e => return some s!"the roots file: {e}"
     | .ok b => return if a == b then none else some "the records differ",
   ioCheck "binding files that agree on a directory, spelled differently, are accepted" do
     let (m, r) ← usrTree
     IO.FS.writeFile (localBindingPath m) (rootsDoc [("usr", r ++ "/other/../machine/inc/")])
     IO.FS.writeFile (r ++ "/" ++ rootsFileName) (rootsDoc [("usr", "machine/inc")])
     match ← usrRecord m with
     | .ok _ => return none
     | .error e => return some e,
   ioCheck "binding files that disagree are an ambiguous binding, naming both" do
     let (m, r) ← usrTree
     let c := (System.FilePath.mk m).parent.get!.toString
     IO.FS.writeFile (c ++ "/" ++ rootsFileName) (rootsDoc [("usr", "../machine/inc")])
     IO.FS.writeFile (r ++ "/" ++ rootsFileName) (rootsDoc [("usr", "other")])
     let e ← loadError m
     return expectHas "error" [e] "the binding of the root 'usr' is ambiguous" <|>
       expectHas "error" [e] s!"{c}/{rootsFileName} binds it to '{c}/../machine/inc'" <|>
       expectHas "error" [e] s!"{r}/{rootsFileName} to '{r}/other'",
   ioCheck "a malformed roots file is refused, naming it" do
     let (m, r) ← usrTree
     IO.FS.writeFile (r ++ "/" ++ rootsFileName) "{\"format\":\"cfrontend/roots\",\"version\":2,\"roots\":{}}"
     let e ← loadError m
     return expectHas "error" [e] s!"{r}/{rootsFileName}: unsupported local binding version"]

def cleanup : TestCase :=
  ioCheck "the temporary directories are removed" do
    for d in ← madeDirs.get do IO.FS.removeDirAll d
    madeDirs.set #[]
    return none

def suites : List (String × List TestCase) :=
  [("pinned environments", manifests ++ paths ++ runs ++ provenance ++ machineRoots ++ [cleanup])]

end LeanCFrontendTests.PinnedTests
