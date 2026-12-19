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

* that the transitive imports of `LeanCFrontend.Pinned.Types` within this
  repository are among `allowed` (basic data: no syntax tree, elaborator,
  lexer, parser or preprocessor module), and that every other module they
  import is from `Init` or `Std`. The walk reads the `import` lines of the
  source files, starting from this repository's root, so it does not
  depend on how Lake stores the built modules;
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
  `LeanCFrontend.Util.Json, `LeanCFrontend.Util.Sha256]

/-- The roots of the other modules the light module may import. -/
def allowedRoots : List Name := [`Init, `Std]

/-- The modules that `mod` imports, transitively, `mod` included, read from
the source files under `root`; those outside `LeanCFrontend` are listed
but not followed. -/
def closure (root : System.FilePath) (mod : Name) : IO (Array Name) := do
  let mut seen : Array Name := #[]
  let mut queue := #[mod]
  while true do
    let some m := queue.back? | break
    queue := queue.pop
    if seen.contains m then continue
    seen := seen.push m
    unless m.getRoot == `LeanCFrontend do continue
    let file := modToFilePath root m "lean"
    let header ← parseImports' (← IO.FS.readFile file) file.toString
    for i in header.imports do queue := queue.push i.module
  return seen

run_meta do
  -- This file is `tests/LeanCFrontendTests/LightPinned.lean`.
  let some root := ((System.FilePath.mk (← getFileName)).parent >>= (·.parent) >>= (·.parent))
    | throwError "cannot find the repository's root from {← getFileName}"
  let mods ← closure root light
  unless mods.size > 1 do
    throwError "the walk found no imports of {light}: {mods}"
  let bad := mods.filter fun m =>
    if m.getRoot == `LeanCFrontend then !allowed.contains m else !allowedRoots.contains m.getRoot
  unless bad.isEmpty do
    throwError "{light} imports modules it must not (only basic data is allowed; see `allowed`):\n{bad}"
  -- The walk is not vacuous: it reaches the elaborator from `LeanCFrontend.Pinned`.
  let heavy ← closure root `LeanCFrontend.Pinned
  for m in [`LeanCFrontend.Elaborate, `LeanCFrontend.Syntax.Lexer,
      `LeanCFrontend.Preprocess.Internal.Engine] do
    unless heavy.contains m do
      throwError "the walk does not find {m} among the imports of LeanCFrontend.Pinned"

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
