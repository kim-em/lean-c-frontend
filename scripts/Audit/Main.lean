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
It reads the module data, but builds no environment.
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

/-- A module name as JSON: the list of its components, so that distinct
names stay distinct (`Name.toString` is not injective: `A.«B.C»` and
`A.B.C` print alike). Module names have no numeric components. -/
def nameJson? : Name → Option (List String)
  | .anonymous => some []
  | .str p s => (nameJson? p).map (· ++ [s])
  | .num .. => none

/-- The imports recorded in every file that `importModules` may read for a
module (`readModuleDataPartsOfMod` and `readIRPartsOfMod` in
`Lean/Environment.lean`): the `.olean`, with the `.olean.server` and
`.olean.private` parts that a `module` has, and the `.ir.sig` and `.ir`
files. It takes the imports to follow from one of them (from the
`.olean.private` or the `.ir`, in some cases); the union covers them all.
The regions are never freed: the names live in them. -/
def moduleImports (file : System.FilePath) : IO (Array Name) := do
  let parts ← do
    let server := file.addExtension "server"
    let priv := file.addExtension "private"
    if (← server.pathExists) || (← priv.pathExists) then
      readModuleDataParts #[file, server, priv]
    else readModuleDataParts #[file]
  let irSig := file.withExtension "ir.sig"
  let ir := file.withExtension "ir"
  let irParts ←
    if (← irSig.pathExists) then
      readModuleDataParts (if (← ir.pathExists) then #[irSig, ir] else #[irSig])
    else if (← ir.pathExists) then
      throw <| IO.userError s!"{ir} exists without {irSig}"
    else pure #[]
  let mut imports : Array Name := #[]
  for (data, _) in parts ++ irParts do
    for i in data.imports do
      unless imports.contains i.module do imports := imports.push i.module
  return imports

/-- The import graph reachable from the modules named by `args`, for
`audit --deps`: every module's `.olean` (as `importModules` resolves it,
through `findOLean`) and its imports (`moduleImports`). A module that
cannot be read gets an `error` instead. -/
partial def depsJson (args : List String) : IO Json := do
  let roots := args.map String.toName
  let mut graph : Std.HashMap Name Json := {}
  let mut order : Array Name := #[]
  let mut todo := roots
  while !todo.isEmpty do
    let mod := todo.head!
    todo := todo.tail!
    if graph.contains mod then continue
    let entry ← try
        let some name := nameJson? mod
          | throw <| IO.userError s!"module name {mod} has a numeric component"
        let file ← findOLean mod
        let imports ← moduleImports file
        todo := imports.toList ++ todo
        let some importsJson := imports.mapM nameJson?
          | throw <| IO.userError s!"an import of {mod} has a numeric component"
        pure <| Json.mkObj [("name", toJson name), ("olean", toJson file.toString),
          ("imports", toJson importsJson)]
      catch e => pure <| Json.mkObj [("name", toJson ((nameJson? mod).getD [])),
          ("error", toJson e.toString)]
    graph := graph.insert mod entry
    order := order.push mod
  return Json.mkObj [
    -- Each argument, with the name of its module.
    ("roots", toJson (args.zip (roots.map fun n => (nameJson? n).getD []))),
    ("modules", toJson (order.map (graph[·]!))),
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
