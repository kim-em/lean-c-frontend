/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Check.Parts

namespace LeanCFrontend.Check

open LeanCFrontend.Ast


/-- `q` with the type tables of `p`: its composites, enums and embedder
builtins. -/
def withTypes (q p : Program) : Program :=
  { q with composites := p.composites, enums := p.enums, builtins := p.builtins }

/-- The environment `Γ` in the program `withTypes q Γ.prog`. -/
abbrev Env.reprog (Γ : Env) (q : Program) : Env := { Γ with prog := withTypes q Γ.prog }

@[simp] theorem withTypes_globals (q p : Program) : (withTypes q p).globals = q.globals := rfl
@[simp] theorem withTypes_functions (q p : Program) : (withTypes q p).functions = q.functions := rfl
@[simp] theorem withTypes_strings (q p : Program) : (withTypes q p).strings = q.strings := rfl
@[simp] theorem withTypes_sharedGlobals (q p : Program) :
    (withTypes q p).sharedGlobals = q.sharedGlobals := rfl
@[simp] theorem withTypes_sharedFunctions (q p : Program) :
    (withTypes q p).sharedFunctions = q.sharedFunctions := rfl

/-- An object `weakUndefined` counts: a weak declaration, not an alias. -/
def weakGlobal (g : GlobalVar) : Bool :=
  g.attrs.weak && g.status == .declaration && g.attrs.aliasOf.isNone

/-- A function `weakUndefined` counts: weak, not defined (but inline), not
an alias. -/
def weakFunction (f : FunctionDecl) : Bool :=
  f.attrs.weak && f.attrs.aliasOf.isNone && (f.definition == .none || f.definition == .inlineOnly)

/-- The symbol tables of `q` extend those of `p`: each of `p`'s lists of
objects, functions, string literals and other names is a prefix of
`q`'s, and the objects and functions `q` adds are not thread-local and
not undefined weak symbols. -/
structure SymsExtend (p q : Program) : Prop where
  globals : p.globals.toList <+: q.globals.toList
  functions : p.functions.toList <+: q.functions.toList
  strings : p.strings.toList <+: q.strings.toList
  sharedGlobals : p.sharedGlobals.toList <+: q.sharedGlobals.toList
  sharedFunctions : p.sharedFunctions.toList <+: q.sharedFunctions.toList
  newGlobals : ∀ g ∈ q.globals.toList.drop p.globals.size, g.threadLocal = false ∧ weakGlobal g = false
  newFunctions : ∀ f ∈ q.functions.toList.drop p.functions.size, weakFunction f = false

theorem prefix_drop {α : Type} {l l' : List α} (h : l <+: l') : l ++ l'.drop l.length = l' := by
  obtain ⟨t, rfl⟩ := h
  simp

section syms
variable {p q : Program} (hS : SymsExtend p q)
include hS

theorem SymsExtend.weakUndefined (s : String) : weakUndefined (withTypes q p) s = weakUndefined p s := by
  have hg := prefix_drop hS.globals
  have hf := prefix_drop hS.functions
  simp only [Check.weakUndefined, withTypes_globals, withTypes_functions, ← Array.any_toList]
  rw [← hg, ← hf, List.any_append, List.any_append]
  have h1 : (q.globals.toList.drop p.globals.toList.length).any (fun g => g.symbol == s && g.attrs.weak &&
      g.status == .declaration && g.attrs.aliasOf.isNone) = false := by
    rw [List.any_eq_false]
    intro g hm
    have := (hS.newGlobals g (by simpa using hm)).2
    simp only [weakGlobal, Bool.and_eq_false_iff] at this
    simp only [Bool.and_eq_true, not_and]
    intro h1 h2
    rcases this with (h | h) | h <;> simp_all
  have h2 : (q.functions.toList.drop p.functions.toList.length).any (fun f => f.symbol == s && f.attrs.weak &&
      f.attrs.aliasOf.isNone && (f.definition == .none || f.definition == .inlineOnly)) = false := by
    rw [List.any_eq_false]
    intro f hm
    have := hS.newFunctions f (by simpa using hm)
    simp only [weakFunction, Bool.and_eq_false_iff] at this
    simp only [Bool.and_eq_true, not_and]
    intro h1 h2
    rcases this with (h | h) | h <;> simp_all
  rw [h1, h2]
  simp

end syms

theorem SymsExtend.constInit (hS : SymsExtend p q)
    (hc : ∀ g ∈ q.globals.toList.drop p.globals.size, (g.type.quals.const && g.init.isSome) = false)
    (s : String) : constInit (withTypes q p) s = constInit p s := by
  have hg := prefix_drop hS.globals
  simp only [Check.constInit, withTypes_globals, ← Array.find?_toList]
  rw [← hg, List.find?_append]
  cases h : p.globals.toList.find? (·.symbol = s) with
  | some g => rfl
  | none =>
    simp only [Option.none_or]
    cases h' : (q.globals.toList.drop p.globals.toList.length).find? (·.symbol = s) with
    | none => rfl
    | some g =>
      have hm := List.mem_of_find?_eq_some h'
      have := hc g (by simpa using hm)
      simp only [Bool.and_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at this
      rcases this with h1 | h1 <;> simp [h1]

theorem namedInit_withTypes {p q : Program} (hc : ∀ s, constInit (withTypes q p) s = constInit p s) :
    ∀ x, namedInit (withTypes q p) x = namedInit p x := by
  intro x
  fun_induction namedInit p x <;> simp_all [namedInit]

-- The judgements of `withTypes q p` and `p` agree where they read only the
-- type tables: definitionally, once structural recursion unfolds.
set_option smartUnfolding false

theorem ptrVal_withTypes {t : Target} {p q : Program} {ld : Bool}
    (hw : ∀ s, weakUndefined (withTypes q p) s = weakUndefined p s)
    (hn : ld = true → ∀ x, namedInit (withTypes q p) x = namedInit p x) :
    ptrVal t (withTypes q p) ld = ptrVal t p ld := by
  have hw' : weakUndefined (withTypes q p) = weakUndefined p := funext hw
  have h1 : lvalAddr._f t (withTypes q p) ld = lvalAddr._f t p ld := by
    funext n f
    delta lvalAddr._f
    with_unfolding_all rfl
  have h2 : ptrVal._f t (withTypes q p) ld = ptrVal._f t p ld := by
    have e1 : iceVal t (withTypes q p) = iceVal t p := by funext x; with_unfolding_all rfl
    have e2 : isNullPtrConst t (withTypes q p) = isNullPtrConst t p := by funext x; with_unfolding_all rfl
    have e3 : arithTruth t (withTypes q p) = arithTruth t p := by funext x; with_unfolding_all rfl
    funext n f
    delta ptrVal._f
    rw [hw', e1, e2, e3]
    cases ld
    · simp only [Bool.not_false, ↓reduceIte]
    · rw [show namedInit (withTypes q p) = namedInit p from funext (hn rfl)]
  funext n x
  delta ptrVal
  rw [h1, h2]


mutual
theorem Compatible.withTypes {t : Target} {p : Program} (q : Program) :
    ∀ {a b : CType}, Compatible t p a b → Compatible t (withTypes q p) a b
  | _, _, .same h => .same h
  | _, _, .enumInt h => .enumInt h
  | _, _, .intEnum h => .intEnum h
  | _, _, .pointer h c => .pointer h (Compatible.withTypes q c)
  | _, _, .array h c h' => .array h (Compatible.withTypes q c) h'
  | _, _, .funProto h c ps => .funProto h (Compatible.withTypes q c) (ParamsCompatible.withTypes q ps)
  | _, _, .funOld h c => .funOld h (Compatible.withTypes q c)
  | _, _, .funProtoOld h c hs => .funProtoOld h (Compatible.withTypes q c) hs
  | _, _, .funOldProto h c hs => .funOldProto h (Compatible.withTypes q c) hs
  | _, _, .atomic c => .atomic (Compatible.withTypes q c)
theorem ParamsCompatible.withTypes {t : Target} {p : Program} (q : Program) :
    ∀ {a b : List QualType}, ParamsCompatible t p a b → ParamsCompatible t (withTypes q p) a b
  | _, _, .nil => .nil
  | _, _, .cons c ps => .cons (Compatible.withTypes q c) (ParamsCompatible.withTypes q ps)
end

theorem ConstWithin.withTypes_iff {p : Program} (q : Program) {x : QualType} :
    ConstWithin (withTypes q p) x ↔ ConstWithin p x := by
  constructor
  · intro h
    induction h with
    | const h => exact .const h
    | elem h _ ih => exact .elem h ih
    | member h hC hm _ ih => exact .member h hC hm ih
    | atomic h _ ih => exact .atomic h ih
  · intro h
    induction h with
    | const h => exact .const h
    | elem h _ ih => exact .elem h ih
    | member h hC hm _ ih => exact .member h hC hm ih
    | atomic h _ ih => exact .atomic h ih

theorem PointeesCompatible.withTypes {t : Target} {p : Program} (q : Program) {a b : CType}
    (h : PointeesCompatible t p a b) : PointeesCompatible t (withTypes q p) a b := by
  cases a <;> cases b <;> simp only [PointeesCompatible] at h ⊢
  exact Compatible.withTypes q h

end LeanCFrontend.Check
