/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Pinned.Types
import Lean

/-!
# The pinned-record types stay light

`LeanCFrontend.Pinned.Types` (#355) holds the types of a pinned
environment's manifest and record, so that a specification can name them
without importing the frontend. This module checks, when it is compiled:

* that the transitive imports of `LeanCFrontend.Pinned.Types` are basic
  data: the modules of this repository among them are in `allowed` (no
  syntax tree, elaborator, lexer, parser or preprocessor module), and
  every other is from `Init` or `Std` (so no `Lean` module, nor any other
  package's). The walk reads the `import` lines of the source files (the
  implicit `import Init` included), this repository's from its root and
  those of `Init` and `Std` from the toolchain's sources, and follows the
  imports of every module of those three roots, so a `Std` module that
  imports `Lean` is caught; it does not depend on how Lake stores the
  built modules. A walk over a made-up graph (`fakeSources`) checks that
  it would be;
* that `InternalCpp.joinPath` and `InternalCpp.dirOf` evaluate in the
  kernel (`decide +kernel`), and that `dirOf` agrees with its former
  definition through `String.revFind?` (`dirOfRevFind`) on a set of paths.
-/

namespace LeanCFrontendTests.LightPinned

open Lean LeanCFrontend.InternalCpp

/-- The light module. -/
def light : Name := `LeanCFrontend.Pinned.Types

/-- The modules of this repository that the light module may import,
directly or not, itself included. -/
def allowed : List Name := [
  light, `LeanCFrontend.Target, `LeanCFrontend.Asm, `LeanCFrontend.Dialect,
  `LeanCFrontend.Profile, `LeanCFrontend.MacroOption,
  -- The warning options of a manifest (#473), and GCC's warning names
  -- they are checked against: data only.
  `LeanCFrontend.Warnings, `LeanCFrontend.GccWarningNames,
  `LeanCFrontend.Util.Json, `LeanCFrontend.Util.Sha256]

/-- The roots of the other modules the light module may import. -/
def allowedRoots : List Name := [`Init, `Std]

/-- The roots whose modules the walk follows. -/
def followedRoots : List Name := [`LeanCFrontend, `Init, `Std]

/-- The modules that `mod` imports, transitively, `mod` included, with the
sources that `read` gives: the imports of the modules of `followedRoots`
are followed (an error if `read` has no source for one), the others are
listed but not followed. -/
def closure (read : Name → IO (Option String)) (mod : Name) : IO (Array Name) := do
  let mut seen : Std.HashSet Name := {}
  let mut out : Array Name := #[]
  let mut queue := #[mod]
  while true do
    let some m := queue.back? | break
    queue := queue.pop
    if seen.contains m then continue
    seen := seen.insert m
    out := out.push m
    unless followedRoots.contains m.getRoot do continue
    let some src ← read m | throw (IO.userError s!"no source file for the module {m}")
    let header ← parseImports' src m.toString
    for i in header.imports do queue := queue.push i.module
  return out

/-- The modules of `mods` that the light module must not import. -/
def forbidden (mods : Array Name) : Array Name :=
  mods.filter fun m =>
    if m.getRoot == `LeanCFrontend then !allowed.contains m else !allowedRoots.contains m.getRoot

/-- The source of a module: this repository's under `repo`, the others under
`core` (the toolchain's `src/lean`). -/
def sourceOf (repo core : System.FilePath) (m : Name) : IO (Option String) := do
  let f := modToFilePath (if m.getRoot == `LeanCFrontend then repo else core) m "lean"
  if ← f.pathExists then return some (← IO.FS.readFile f) else return none

/-- A made-up graph in which an allowed module imports a `Std` module that
imports `Lean`: the walk must report `Lean`. -/
def fakeSources (m : Name) : IO (Option String) :=
  return match m with
  | `LeanCFrontend.Util.Json => some "prelude\nimport Std.Fake"
  | `Std.Fake => some "prelude\nimport Init.Fake\nimport Lean"
  | `Init.Fake => some "prelude"
  | _ => none

run_meta do
  -- This file is `tests/LeanCFrontendTests/LightPinned.lean`.
  let file ← IO.FS.realPath (← getFileName)
  let some repo := file.parent >>= (·.parent) >>= (·.parent)
    | throwError "cannot find the repository's root from {file}"
  -- The `lean` running this file is the toolchain's `bin/lean`.
  let some sysroot := (← IO.appDir).parent
    | throwError "cannot find the toolchain from {← IO.appDir}"
  let core := sysroot / "src" / "lean"
  unless ← (core / "Init.lean").pathExists do
    throwError "the toolchain's sources are not at {core}"
  let read := sourceOf repo core
  let mods ← closure read light
  for m in [`LeanCFrontend.Target, `Init.Prelude] do
    unless mods.contains m do
      throwError "the walk does not find {m} among the imports of {light}: {mods}"
  let bad := forbidden mods
  unless bad.isEmpty do
    throwError "{light} imports modules it must not (only basic data is allowed; see `allowed`):\n{bad}"
  -- The walk is not vacuous: it reaches the elaborator from `LeanCFrontend.Pinned`,
  let heavy ← closure read `LeanCFrontend.Pinned
  for m in [`LeanCFrontend.Elaborate, `LeanCFrontend.Syntax.Lexer,
      `LeanCFrontend.Preprocess.Internal.Engine] do
    unless heavy.contains m do
      throwError "the walk does not find {m} among the imports of LeanCFrontend.Pinned"
  -- and it follows `Std` to a `Lean` that a `Std` module would import.
  let fake ← closure fakeSources `LeanCFrontend.Util.Json
  unless forbidden fake == #[`Lean] do
    throwError "the walk over the made-up graph reports {forbidden fake}, not [Lean]: {fake}"

/-! ## The path helpers evaluate in the kernel -/

example : joinPath "inc" "a.h" = "inc/a.h" := by decide +kernel
example : joinPath "inc/" "a.h" = "inc/a.h" := by decide +kernel
example : joinPath "" "a.h" = "a.h" := by decide +kernel
example : joinPath "/usr/include" "sys/types.h" = "/usr/include/sys/types.h" := by decide +kernel

example : dirOf "inc/sys/a.h" = "inc/sys/" := by decide +kernel
example : dirOf "a.h" = "" := by decide +kernel
example : dirOf "/a.h" = "/" := by decide +kernel
example : dirOf "" = "" := by decide +kernel
example : dirOf "src/" = "src/" := by decide +kernel
example : dirOf "src/ü/é.h" = "src/ü/" := by decide +kernel

/-- `dirOf` as it was defined before #355. -/
def dirOfRevFind (path : String) : String :=
  match path.revFind? (· == '/') with
  | some p => path.extract path.startPos (p.next?.getD p)
  | none => ""

/-- Paths for the comparison: empty, slashes only, doubled slashes,
non-ASCII characters, and a long one. -/
def paths : List String :=
  ["", "/", "//", "a", "a/", "/a", "a/b", "a//b", "a/b/", "/a/b/c.h", "./a.h", "../x/y",
   "ü", "ü/é", "日本/語.h", "a/ü/", "x\\y/z"] ++
  [String.intercalate "/" ((List.range 300).map toString)]

run_meta do
  for p in paths do
    unless dirOf p == dirOfRevFind p do
      throwError "dirOf {repr p} is {repr (dirOf p)}, where the former definition gives {repr (dirOfRevFind p)}"

end LeanCFrontendTests.LightPinned
