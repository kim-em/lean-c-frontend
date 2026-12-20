/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import Lean

/-!
# Audit for forbidden constructs

Checks every constant defined in the modules named on the command line
(`scripts/audit.sh` passes every Lean module of the repository: the
library, the CLI's `Main`, the tests and this audit):

* it depends on no axiom other than `propext`, `Quot.sound` and
  `Classical.choice` (so no `sorryAx`, no user `axiom`, and no
  `Lean.ofReduceBool` from `native_decide`);
* it carries no `@[extern]` or `@[implemented_by]` attribute, apart from
  the `ctorIdx` functions that Lean itself generates for inductive types.

Each module is loaded on its own, because several of them define `main`.

`audit --deps MODULE...` instead prints, as JSON, what `scripts/audit-cache.py`
needs to key a cached result: the import graph reachable from the modules
(each module's `.olean` file, found as `importModules` finds it, and its
imports), the allowed axioms, and the Lean version this tool was built with.
It reads only the headers of the `.olean` files, not their environments.
-/

open Lean

def allowedAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]

/-- Audit one module: the number of constants checked, and the problems. -/
def auditModule (mod : Name) : IO (Nat × Array String) := do
  let env ← importModules #[{ module := mod }] {} (trustLevel := 0)
  let some modIdx := env.getModuleIdx? mod
    | return (0, #[s!"{mod}: not loaded"])
  let mut bad : Array String := #[]
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if env.getModuleIdxFor? n != some modIdx then continue
    names := names.push n
    if ci matches .axiomInfo _ then bad := bad.push s!"{n}: is an axiom"
    if isExtern env n then bad := bad.push s!"{n}: has @[extern]"
    -- Lean generates `I.ctorIdx` with `@[implemented_by]` for every
    -- inductive `I`; that is compiler output, not code written here.
    let generatedCtorIdx := match n with
      | .str p "ctorIdx" => (env.find? p).any (·.isInductive)
      | _ => false
    if (Compiler.implementedByAttr.getParam? env n).isSome && !generatedCtorIdx then
      bad := bad.push s!"{n}: has @[implemented_by]"
  -- The same axiom collection as `#print axioms`.
  let ctx : Core.Context := { fileName := "<audit>", fileMap := default }
  let (axiomsOf, _) ← (names.mapM fun n => return (n, ← collectAxioms n) : CoreM _).toIO ctx { env }
  for (n, axs) in axiomsOf do
    for ax in axs do
      if !allowedAxioms.contains ax then bad := bad.push s!"{n}: depends on axiom {ax}"
  return (names.size, bad.map (s!"{mod}: " ++ ·))

/-- The import graph reachable from `roots`, for `audit --deps`: every
module's `.olean` (as `importModules` resolves it, through `findOLean`) and
its imports, which `importModules` takes from the same `.olean`. A module
that cannot be read gets an `error` instead. -/
partial def depsJson (args : List String) : IO Json := do
  let roots := args.map String.toName
  let mut graph : Std.HashMap Name Json := {}
  let mut todo := roots.reverse
  while !todo.isEmpty do
    let mod := todo.head!
    todo := todo.tail!
    if graph.contains mod then continue
    let entry ← try
        let file ← findOLean mod
        -- The region is never freed: the names in `imports` live in it.
        let (data, _) ← readModuleData file
        let imports := data.imports.map (·.module)
        todo := imports.toList ++ todo
        pure <| Json.mkObj [("olean", toJson file.toString),
          ("imports", toJson (imports.map (·.toString)))]
      catch e => pure <| Json.mkObj [("error", toJson e.toString)]
    graph := graph.insert mod entry
  return Json.mkObj [
    -- Each argument, with the name of its module in `modules`.
    ("roots", toJson (args.zip (roots.map (·.toString)))),
    ("modules", Json.mkObj (graph.toList.map fun (n, j) => (n.toString, j))),
    ("allowedAxioms", toJson (allowedAxioms.map (·.toString))),
    ("lean", toJson s!"{Lean.versionString} {Lean.githash}")]

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  if let "--deps" :: mods := args then
    IO.println (← depsJson mods).compress
    return 0
  if args.isEmpty then
    IO.eprintln "usage: audit MODULE..."; return 1
  let mut total := 0
  let mut bad : Array String := #[]
  for a in args do
    let mod := a.toName
    let sp ← searchPathRef.get
    let some _ ← sp.findWithExt "olean" mod
      | bad := bad.push s!"{mod}: no compiled module found (is it part of a Lake target?)"
    let (n, b) ← auditModule mod
    total := total + n
    bad := bad ++ b
  for b in bad do IO.eprintln s!"audit: {b}"
  IO.println s!"audit: checked {total} constants in {args.length} modules, {bad.size} problems"
  return if bad.isEmpty then 0 else 1
