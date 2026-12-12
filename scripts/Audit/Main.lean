/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import Lean
import LeanCFrontend

/-!
# Audit for forbidden constructs

Loads the compiled library and checks every constant defined in the
`LeanCFrontend` modules:

* it depends on no axiom other than `propext`, `Quot.sound` and
  `Classical.choice` (so no `sorryAx`, no user `axiom`, and no
  `Lean.ofReduceBool` from `native_decide`);
* it carries no `@[extern]` or `@[implemented_by]` attribute, apart from
  the `ctorIdx` functions that Lean itself generates for inductive types.
-/

open Lean

def allowedAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `LeanCFrontend }] {} (trustLevel := 0)
  let ourModules : Std.HashSet Nat := Id.run do
    let mut s := {}
    for h : i in [0:env.header.moduleNames.size] do
      if (`LeanCFrontend).isPrefixOf env.header.moduleNames[i] then s := s.insert i
    return s
  let mut bad : Array String := #[]
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    let some modIdx := env.getModuleIdxFor? n | continue
    if !ourModules.contains modIdx.toNat then continue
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
  for b in bad do IO.eprintln s!"audit: {b}"
  IO.println s!"audit: checked {names.size} constants, {bad.size} problems"
  return if bad.isEmpty then 0 else 1
