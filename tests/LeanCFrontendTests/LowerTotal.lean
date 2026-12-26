/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Harness
import LeanCFrontend
import Lean

/-!
# Lowering is a function a proof can unfold

PLAN.md, *Staged elaboration*: a proof about a program as written states
`TypedSource.lower t = .ok p` and reasons about `lower`, so every constant
that `lower` depends on must have a definition the kernel can unfold. A
`partial def` is compiled to an `opaque` constant, whose equations a proof
cannot use, and an `unsafe` one has none.

This module walks, when it is compiled, every constant reachable from
`TypedSource.lower` in the kernel's terms (through the types and values of
definitions and the reduction rules of recursors, not through proofs) and
fails to compile if one of them is `opaque`, `unsafe`
or an axiom, apart from what core itself provides:

* the axioms `propext`, `Quot.sound` and `Classical.choice`;
* the primitive `opaque` constants of core that `lower` reaches, listed in
  `allowedCoreOpaque`, each with the reason it is reached. They are
  primitives, not partial functions: core gives no definition to unfold.

The check is about the kernel's definitions, which a proof unfolds, not
about the compiled call graph, which runs: the compiler replaces some
definitions by others, which the walk does not follow and need not be
total or safe. Core's own replacements (`Array.mapM`, `Array.attachWith`
and `withPtrAddr` run as unsafe implementations), the `ctorIdx` functions
Lean generates, and this repository's `@[csimp]` lemmas (`CType.same` runs
as `CType.sameFast`, which a lemma proves equal to it) are such
replacements. The audit, `scripts/audit.sh`, refuses any other
replacement in this repository, and every axiom but the three above.

It also checks that the walk reports a `partial def` and an `opaque`
reachable through a definition (`Probe` below), so that the check is not
vacuous.
-/

namespace LeanCFrontendTests.LowerTotal

open Lean

/-- The primitive `opaque` constants of core that `lower` may reach. -/
def allowedCoreOpaque : List Name := [
  -- `String.append` (`++`, `s!`), in the messages of a `LowerError` and of
  -- core's `panic!` (`HashMap.get!`).
  ``String.Internal.append,
  -- The `Hashable String` instance of the hash maps of `Link.fixAtomics`.
  ``String.hash,
  -- `USize.size`, through the hash maps' bucket indices.
  ``System.Platform.getNumBits]

def allowedAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]

/-- Whether a constant is from core (`Init`, `Std` or `Lean`). -/
def isCore (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => match env.header.moduleNames[i.toNat]? with
    | some m => [`Init, `Std, `Lean].contains m.getRoot
    | none => false
  | none => false

/-- What is wrong with the constant `n` for a definition a proof unfolds,
if anything. -/
def problem? (env : Environment) (n : Name) (ci : ConstantInfo) : Option String :=
  if ci.isUnsafe then some "is unsafe"
  else if ci matches .axiomInfo _ then
    if allowedAxioms.contains n then none else some "is an axiom"
  else if ci matches .opaqueInfo _ then
    if isCore env n && allowedCoreOpaque.contains n then none
    else some "is opaque (a partial def, or an opaque constant)"
  else none

/-- The problems of the constants reachable from `root` (`problem?`),
each with the path from `root` that reaches it. -/
def problems (root : Name) : CoreM (Array String) := do
  let env ← getEnv
  let mut parent : NameMap Name := {}
  let mut seen : NameHashSet := ({} : NameHashSet).insert root
  let mut queue := #[root]
  let mut i := 0
  let mut out := #[]
  -- Each constant enters the queue once.
  while h : i < queue.size do
    let n := queue[i]
    i := i + 1
    let some ci := env.find? n
      | out := out.push s!"{n}: not in the environment"; continue
    if let some why := problem? env n ci then
      let mut path := [n]
      let mut c := n
      while c != root do
        match parent.find? c with
        | some p => path := p :: path; c := p
        | none => break
      out := out.push s!"{n} {why}, reached through {" → ".intercalate (path.map toString)}"
    -- A proof is not unfolded; an opaque constant's value cannot be.
    if ci matches .thmInfo _ | .opaqueInfo _ then continue
    -- A recursor has no value, but reduces by its rules, whose right-hand
    -- sides may use other constants (the recursors of the types it is
    -- nested with, such as `StaticInit.rec_1`).
    let rules := match ci with
      | .recInfo r => r.rules.foldl (fun acc rule => acc ++ rule.rhs.getUsedConstants) #[]
      | _ => #[]
    let deps := ci.type.getUsedConstants ++ (ci.value?.map (·.getUsedConstants)).getD #[] ++ rules
    for d in deps do
      unless seen.contains d do
        seen := seen.insert d
        parent := parent.insert d n
        queue := queue.push d
  return out

/-! The probes: a definition that reaches a `partial def` and an
`opaque`, each of which the walk must report. -/

namespace Probe
partial def loop (n : Nat) : Nat := if n = 0 then 0 else loop (n - 1)
opaque hidden : Nat → Nat
def inner (n : Nat) : Nat := loop n
def root (n : Nat) : Nat := inner n + hidden n
end Probe

run_meta do
  let found ← problems ``Probe.root
  for n in [``Probe.loop, ``Probe.hidden] do
    unless found.any (·.startsWith s!"{n} ") do
      throwError "the walk does not report {n}: {found}"
  let bad ← problems ``LeanCFrontend.TypedSource.lower
  unless bad.isEmpty do
    throwError "TypedSource.lower reaches constants that a proof cannot unfold:\n{"\n".intercalate bad.toList}"

/-! ## The typed source's name queries reduce in the kernel

`TypedSource.Expr.namesLocal` and `Expr.namesGlobal` (and the statement
ones) are structural: a proof unfolds them, and the kernel decides them.
The compiled code runs `Expr.namesLocalFast` and the others instead
(`@[csimp]`), which do not walk twice the operands of an atomic compound
assignment that its lowering holds again (#658), and which the walk does
not follow. -/

run_meta do
  for root in [``LeanCFrontend.TypedSource.Expr.namesLocal, ``LeanCFrontend.TypedSource.Expr.namesGlobal,
               ``LeanCFrontend.TypedSource.Stmt.namesLocal, ``LeanCFrontend.TypedSource.Stmt.namesGlobal] do
    let bad ← problems root
    unless bad.isEmpty do
      throwError "{root} reaches constants that a proof cannot unfold:\n{"\n".intercalate bad.toList}"

namespace Names
open LeanCFrontend LeanCFrontend.TypedSource

/-- `a += 1` for an atomic local `a`, whose lowering holds the operands
again, the same values. -/
def lhs : TypedSource.Expr := .mk (.var (.local "a")) (.ofType (.atomic (.int .int) 4 4)) .lvalue default {}
def rhs : TypedSource.Expr := .mk (.intConst 1) (.ofType (.int .int)) .rvalue default {}
def low : TypedSource.Expr :=
  .mk (.atomicRMW (.arith .add (.signed 32) (.ofType (.int .int)) .usualArith .assign false) lhs rhs false
    .seqCst) rhs.ty .rvalue default {}
def expr : TypedSource.Expr := .mk (.atomicCompound "+=" lhs (some rhs) (.native low)) rhs.ty .rvalue default {}
def body : TypedSource.Stmt := .asm default ⟨[]⟩ ⟨[expr]⟩

example : expr.namesLocal (· == "b") = false := by decide +kernel
example : expr.namesLocal (· == "a") = true := by decide +kernel
example : expr.namesGlobal (· == "a") = false := by decide +kernel
example : body.namesLocal (· == "b") = false := by decide +kernel
example : body.namesGlobal (fun _ => true) = false := by decide +kernel

end Names

/-- The compiled queries agree with the definitions on `Names.expr`. -/
def namesCompiled : TestCase :=
  { name := "the compiled name queries on an atomic compound assignment", run := do
      let got := [LeanCFrontend.TypedSource.Expr.namesLocal (· == "b") Names.expr,
        LeanCFrontend.TypedSource.Expr.namesLocal (· == "a") Names.expr,
        LeanCFrontend.TypedSource.Expr.namesGlobal (· == "a") Names.expr,
        LeanCFrontend.TypedSource.Stmt.namesLocal (· == "a") Names.body,
        LeanCFrontend.TypedSource.Stmt.namesGlobal (fun _ => true) Names.body]
      return if got == [false, true, false, true, false] then none else some s!"{got}" }

/-! ## Lowering stays stack-safe

`Link.fixAtomics` (which `lower` runs when `earlyAtomics` is set) maps the
parameter types of every prototype: a very long one must not use a stack
frame per parameter (`Link.mapFT`, through `List.map`, which runs as the
tail-recursive `List.mapTR`). -/

/-- The C source of a prototype with `n` parameters, after an atomic type
formed while its base was incomplete (so `earlyAtomics` is set). -/
def longPrototype (n : Nat) : String :=
  "struct S; _Atomic struct S *p; struct S { int x; };\n" ++
  "void f(" ++ ", ".intercalate (List.replicate n "int") ++ ");\n"

def env : LeanCFrontend.Env := LeanCFrontend.Env.x86_64LinuxGlibc #[]

def longParams : TestCase :=
  { name := "Link.mapFT maps a function type of 4000000 parameters", run := do
      let n := 4000000
      let int : LeanCFrontend.Ast.QualType := .ofType (.int .int)
      let r : LeanCFrontend.Link.Remap := { comp := #[], enum := #[], sym := id }
      match LeanCFrontend.Link.mapFT r (.mk int (List.replicate n int) false true) with
      | .mk _ ps _ _ => return if ps.length == n then none else some s!"{ps.length} parameters" }

def longPrototypeLowers : TestCase :=
  { name := "a prototype of 100000 parameters lowers with earlyAtomics", run := do
      match LeanCFrontend.typeSource env (longPrototype 100000) with
      | .error ds => return some s!"typing failed: {ds.toList.map (·.render)}"
      | .ok t =>
        unless t.program.earlyAtomics do return some "earlyAtomics is not set"
        match LeanCFrontend.TypedSource.lower t.program with
        | .error e => return some s!"lowering failed: {e.msg}"
        | .ok p =>
          let some f := p.functions.find? (·.name == "f") | return some "no function f"
          return if f.type.params.length == 100000 then none
            else some s!"{f.type.params.length} parameters" }

def suites : List (String × List TestCase) :=
  [("lowering stack", [longParams, longPrototypeLowers]), ("typed name queries", [namesCompiled])]

end LeanCFrontendTests.LowerTotal
