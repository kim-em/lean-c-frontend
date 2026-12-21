/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Check.Parts
import LeanCFrontend.Check.Same

namespace LeanCFrontend.Check

/-!
# Monotonicity of the judgements, and shared headers (issue #273)

`p ≤ q` (`Extends p q`) says that `q` extends `p`: the same type tables
(composites, enums, embedder builtins); `p`'s objects, functions, string
literals and other names of symbols are prefixes of `q`'s lists; and what
`q` adds is neither thread-local nor an undefined weak symbol. Then the
judgements of `WellTyped` are monotone (`FunctionWT.extend`,
`GlobalWT.extend`, the latter where `q` adds no named constant,
`ConstsExtend`). `checkExtends p q` and `checkConstsExtend p q` decide
these by reduction (`extends_of_check`, `constsExtend_of_check`).

A unit that includes a header extends the *header program* (a unit that
only includes the header) when the two elaborated programs have equal
type tables and the header's declarations are unchanged prefixes of the
unit's, their recorded positions included. A position's `offset` counts
bytes of its own file's text (#402), so the header's positions do not
depend on the unit's name or on the text before the `#include`; the unit
includes the header before any declaration of its own (docs/INTERFACE.md,
*Proofs by reduction*). The
parts of the header program (`Check.Parts`) are proved once, and
`wellTyped_of_extends` assembles `WellTyped` of each unit from them,
`p ≤ q`, and the parts of the unit after the end of the header's lists.

Why these conditions:
* the type tables are equal, not extended: the judgements rely on facts
  about every composite and enum, some negative (an incomplete type, a
  type with no `const` member, `ConstWithin`), which a unit could change
  by completing or adding one;
* the lists are prefixes, so every entry of `p`'s is in `q`'s, at the
  same index (a unit that defines a function the header declares
  replaces the declaration, and does not extend the header program). The
  judgements ask only that an entry of the symbol be in the list. A
  prefix does not make the symbols of `q` unique: `q` may add an object
  or function with a symbol of `p`'s, which the checker's symbol table
  would then resolve to the new entry. That `WellTyped` rules out, by
  `checkProgramFacts` (unique symbols), which `wellTyped_of_extends`
  requires of `q` itself, not by `p ≤ q`;
* the added objects and functions are not thread-local or undefined weak
  symbols, which the judgements of `p`'s declarations rule out by name
  (`asmSymbolicImm`, `weakUndefined`);
* an added named constant could change the value of an address constant
  of `p`'s (`namedInit`), hence `ConstsExtend` for the objects.

The transport goes through `withTypes q p`, `q` with `p`'s type tables:
the judgements of `p` and of `withTypes q p` read the type tables alike,
and the symbol tables of the latter extend those of `p`.
-/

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
not undefined weak symbols. It does not say that `q`'s symbols are
unique (`checkProgramFacts` checks that of `q`). -/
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
  | _, _, .linkedTag h => .linkedTag h
  | _, _, .atomicLinkedTag h => .atomicLinkedTag h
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

theorem SymsExtend.find?_threadLocal {p q : Program} (hS : SymsExtend p q) (s : String) :
    (q.globals.find? (·.symbol == s)).all (!·.threadLocal) =
      (p.globals.find? (·.symbol == s)).all (!·.threadLocal) := by
  have hg := prefix_drop hS.globals
  simp only [← Array.find?_toList]
  rw [← hg, List.find?_append]
  cases h : p.globals.toList.find? (·.symbol == s) with
  | some g => rfl
  | none =>
    simp only [Option.none_or]
    cases h' : (q.globals.toList.drop p.globals.toList.length).find? (·.symbol == s) with
    | none => rfl
    | some g =>
      have hm := List.mem_of_find?_eq_some h'
      have := (hS.newGlobals g (by simpa using hm)).1
      simp [this]

theorem SymsExtend.funHasLabel {p q : Program} (hS : SymsExtend p q) {f l : String} {n : Option String}
    (h : funHasLabel p f l n = true) : funHasLabel (withTypes q p) f l n = true := by
  simp only [Check.funHasLabel, List.any_eq_true, List.mem_append] at h ⊢
  obtain ⟨fd, hm, h⟩ := h
  refine ⟨fd, ?_, h⟩
  rcases hm with hm | hm
  · exact .inl (hS.functions.subset hm)
  · exact .inr (hS.sharedFunctions.subset hm)

theorem asmSymbolicImm_reprog {Γ : Env} {q : Program} (hS : SymsExtend Γ.prog q) :
    asmSymbolicImm (Γ.reprog q) = asmSymbolicImm Γ := by
  have hp : ptrVal Γ.target (withTypes q Γ.prog) false = ptrVal Γ.target Γ.prog false :=
    ptrVal_withTypes (SymsExtend.weakUndefined hS) (fun h => nomatch h)
  have e1 : isIntegerTy (withTypes q Γ.prog) = isIntegerTy Γ.prog := by funext x; with_unfolding_all rfl
  have e2 : sizeOfTy Γ.target (withTypes q Γ.prog) = sizeOfTy Γ.target Γ.prog := by
    funext x; with_unfolding_all rfl
  funext x
  simp only [asmSymbolicImm, hp, withTypes_globals, hS.find?_threadLocal, e1, e2]

theorem LabelAddrOK.reprog {Γ : Env} {q : Program} (hS : SymsExtend Γ.prog q) {f l : String}
    {T : QualType} {cat : ValueCat} (h : LabelAddrOK Γ f l T cat) : LabelAddrOK (Γ.reprog q) f l T cat := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  revert h4
  cases Γ.fnSymbol with
  | some s => exact id
  | none => exact hS.funHasLabel

theorem AsmOK.reprog {Γ : Env} {q : Program} (hS : SymsExtend Γ.prog q) {a : AsmInfo}
    {outs ins : Array Expr} (h : AsmOK Γ a outs ins) : AsmOK (Γ.reprog q) a outs ins := by
  have e := asmSymbolicImm_reprog hS
  unfold AsmOK AsmInputOK at h ⊢
  rw [e]
  with_unfolding_all exact h

theorem PtrDiffOK.reprog {Γ : Env} {q : Program} (_hS : SymsExtend Γ.prog q) {l r : Expr} {sz : Nat}
    {T : QualType} {cat : ValueCat} (h : PtrDiffOK Γ l r sz T cat) : PtrDiffOK (Γ.reprog q) l r sz T cat := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, h3, h4, by with_unfolding_all exact h5, by with_unfolding_all exact h6, h7,
    PointeesCompatible.withTypes q h8⟩

theorem VMPtrDiffOK.reprog {Γ : Env} {q : Program} (_hS : SymsExtend Γ.prog q) {l r sz : Expr}
    {T : QualType} {cat : ValueCat} (h : VMPtrDiffOK Γ l r sz T cat) :
    VMPtrDiffOK (Γ.reprog q) l r sz T cat := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, h3, h4, by with_unfolding_all exact h5, by with_unfolding_all exact h6,
    PointeesCompatible.withTypes q h7, by with_unfolding_all exact h8⟩

theorem CasesOK.reprog {Γ : Env} {q : Program} {cs : List (CaseLabel × Live)} (h : CasesOK Γ cs) :
    CasesOK (Γ.reprog q) cs :=
  ⟨h.distinct, h.oneDefault, h.vm⟩

mutual
theorem ExprWT.reprog {q : Program} : ∀ {Γ : Env} {e : Expr}, ExprWT Γ e →
    SymsExtend Γ.prog q → ExprWT (Γ.reprog q) e
  | _, _, .varLocal h0 h1 h2 h3 h4 h5, hS =>
    .varLocal (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact h2) (by with_unfolding_all exact h3) (by with_unfolding_all exact h4) (by with_unfolding_all exact h5)
  | _, _, .varGlobal h0 h1 h2 h3 h4 h5, hS =>
    .varGlobal (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (hS.globals.subset h2) (by with_unfolding_all exact h3) (by with_unfolding_all exact h4) (Compatible.withTypes q h5)
  | _, _, .varFunction h0 h1 h2 h3 h4 h5, hS =>
    .varFunction (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (hS.functions.subset h2) (by with_unfolding_all exact h3) (by with_unfolding_all exact h4) (Compatible.withTypes q h5)
  | _, _, .varSharedGlobal h0 h1 h2 h3 h4 h5 h6 h7, hS =>
    .varSharedGlobal (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (hS.sharedGlobals.subset h2) (by with_unfolding_all exact h3) (by with_unfolding_all exact h4) (let ⟨o, ho, hs⟩ := h5; ⟨o, hS.globals.subset ho, hs⟩) (by with_unfolding_all exact h6) (Compatible.withTypes q h7)
  | _, _, .varSharedFunction h0 h1 h2 h3 h4 h5 h6 h7, hS =>
    .varSharedFunction (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (hS.sharedFunctions.subset h2) (by with_unfolding_all exact h3) (by with_unfolding_all exact h4) (let ⟨o, ho, hs⟩ := h5; ⟨o, hS.functions.subset ho, hs⟩) (by with_unfolding_all exact h6) (Compatible.withTypes q h7)
  | _, _, .intConst h0 h1, hS =>
    .intConst (by with_unfolding_all exact h0) (by with_unfolding_all exact h1)
  | _, _, .sizeofType h0 h1, hS =>
    .sizeofType (by with_unfolding_all exact h0) (by with_unfolding_all exact h1)
  | _, _, .alignofType h0 h1, hS =>
    .alignofType (by with_unfolding_all exact h0) (by with_unfolding_all exact h1)
  | _, _, .vlaSizeof h0 h1 h2, hS =>
    .vlaSizeof (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact ExprWT.reprog h2 hS)
  | _, _, .floatConst h0 h1, hS =>
    .floatConst (by with_unfolding_all exact h0) (by with_unfolding_all exact h1)
  | _, _, .complexConst h0 h1, hS =>
    .complexConst (by with_unfolding_all exact h0) (by with_unfolding_all exact h1)
  | _, _, .stringLit h0 h1 h2 h3 h4, hS =>
    .stringLit (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (hS.strings.subset h2) (by with_unfolding_all exact h3) (by with_unfolding_all exact h4)
  | _, _, .conv h0 h1 h2 h3 h5 h4, hS =>
    .conv (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact h2) (by with_unfolding_all exact h3) (by with_unfolding_all exact h5) (by with_unfolding_all exact ExprWT.reprog h4 hS)
  | _, _, .unary h0 h1 h2, hS =>
    .unary (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact ExprWT.reprog h2 hS)
  | _, _, .logNot h0 h1 h2, hS =>
    .logNot (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact ExprWT.reprog h2 hS)
  | _, _, .arith h0 h1 h2 h3, hS =>
    .arith (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact ExprWT.reprog h2 hS) (by with_unfolding_all exact ExprWT.reprog h3 hS)
  | _, _, .cmp h0 h1 h2 h3, hS =>
    .cmp (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact ExprWT.reprog h2 hS) (by with_unfolding_all exact ExprWT.reprog h3 hS)
  | _, _, .ptrAdd h0 h1 h2 h3, hS =>
    .ptrAdd (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact ExprWT.reprog h2 hS) (by with_unfolding_all exact ExprWT.reprog h3 hS)
  | _, _, .ptrDiff h0 h1 h2 h3, hS =>
    .ptrDiff (by with_unfolding_all exact h0) (PtrDiffOK.reprog hS h1) (by with_unfolding_all exact ExprWT.reprog h2 hS) (by with_unfolding_all exact ExprWT.reprog h3 hS)
  | _, _, .vmPtrAdd h0 h1 h2 h3 h4, hS =>
    .vmPtrAdd (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact ExprWT.reprog h2 hS) (by with_unfolding_all exact ExprWT.reprog h3 hS) (by with_unfolding_all exact ExprWT.reprog h4 hS)
  | _, _, .vmPtrDiff h0 h1 h2 h3 h4, hS =>
    .vmPtrDiff (by with_unfolding_all exact h0) (VMPtrDiffOK.reprog hS h1) (by with_unfolding_all exact ExprWT.reprog h2 hS) (by with_unfolding_all exact ExprWT.reprog h3 hS) (by with_unfolding_all exact ExprWT.reprog h4 hS)
  | _, _, .logAnd h0 h1 h2 h3, hS =>
    .logAnd (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact ExprWT.reprog h2 hS) (by with_unfolding_all exact ExprWT.reprog h3 hS)
  | _, _, .logOr h0 h1 h2 h3, hS =>
    .logOr (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact ExprWT.reprog h2 hS) (by with_unfolding_all exact ExprWT.reprog h3 hS)
  | _, _, .cond h0 h1 h2 h3 h4, hS =>
    .cond (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact ExprWT.reprog h2 hS) (by with_unfolding_all exact ExprWT.reprog h3 hS) (by with_unfolding_all exact ExprWT.reprog h4 hS)
  | _, _, .comma h0 h1 h2 h3, hS =>
    .comma (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact ExprWT.reprog h2 hS) (by with_unfolding_all exact ExprWT.reprog h3 hS)
  | _, _, .deref h0 h1 h2, hS =>
    .deref (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact ExprWT.reprog h2 hS)
  | _, _, .addrOf h0 h1 h2 h3, hS =>
    .addrOf (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact h2) (by with_unfolding_all exact ExprWT.reprog h3 hS)
  | _, _, .labelAddr h0 h1, hS =>
    .labelAddr (by with_unfolding_all exact h0) (LabelAddrOK.reprog hS h1)
  | _, _, .member h0 h1 h2, hS =>
    .member (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact ExprWT.reprog h2 hS)
  | _, _, .bitField h0 h1 h2, hS =>
    .bitField (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact ExprWT.reprog h2 hS)
  | _, _, .complexPart h0 h1 h2, hS =>
    .complexPart (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact ExprWT.reprog h2 hS)
  | _, _, .assign h0 h1 h2 h3 h4, hS =>
    .assign (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (fun hc => h2 ((ConstWithin.withTypes_iff q).1 hc)) (by with_unfolding_all exact ExprWT.reprog h3 hS) (by with_unfolding_all exact ExprWT.reprog h4 hS)
  | _, _, .compoundAssign h0 h1 h2 h3 h4, hS =>
    .compoundAssign (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (fun hc => h2 ((ConstWithin.withTypes_iff q).1 hc)) (by with_unfolding_all exact ExprWT.reprog h3 hS) (by with_unfolding_all exact ExprWT.reprog h4 hS)
  | _, _, .ptrCompoundAssign h0 h1 h2 h3 h4, hS =>
    .ptrCompoundAssign (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (fun hc => h2 ((ConstWithin.withTypes_iff q).1 hc)) (by with_unfolding_all exact ExprWT.reprog h3 hS) (by with_unfolding_all exact ExprWT.reprog h4 hS)
  | _, _, .intPtrAddAssign h0 h1 h2 h3 h4, hS =>
    .intPtrAddAssign (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (fun hc => h2 ((ConstWithin.withTypes_iff q).1 hc)) (by with_unfolding_all exact ExprWT.reprog h3 hS) (by with_unfolding_all exact ExprWT.reprog h4 hS)
  | _, _, .incDec h0 h1 h2 h3, hS =>
    .incDec (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (fun hc => h2 ((ConstWithin.withTypes_iff q).1 hc)) (by with_unfolding_all exact ExprWT.reprog h3 hS)
  | _, _, .ptrIncDec h0 h1 h2 h3, hS =>
    .ptrIncDec (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (fun hc => h2 ((ConstWithin.withTypes_iff q).1 hc)) (by with_unfolding_all exact ExprWT.reprog h3 hS)
  | _, _, .vmPtrCompoundAssign h0 h1 h2 h3 h4 h5, hS =>
    .vmPtrCompoundAssign (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (fun hc => h2 ((ConstWithin.withTypes_iff q).1 hc)) (by with_unfolding_all exact ExprWT.reprog h3 hS) (by with_unfolding_all exact ExprWT.reprog h4 hS) (by with_unfolding_all exact ExprWT.reprog h5 hS)
  | _, _, .vmPtrIncDec h0 h1 h2 h3 h4, hS =>
    .vmPtrIncDec (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (fun hc => h2 ((ConstWithin.withTypes_iff q).1 hc)) (by with_unfolding_all exact ExprWT.reprog h3 hS) (by with_unfolding_all exact ExprWT.reprog h4 hS)
  | _, _, .vlaBoundExpr h0 h1 h2 h3 h4 h5, hS =>
    .vlaBoundExpr (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact h2) (by with_unfolding_all exact h3) (by with_unfolding_all exact ExprWT.reprog h4 hS) (by with_unfolding_all exact ExprWT.reprog h5 hS)
  | _, _, .call h0 h1 h2 h3 h4, hS =>
    .call (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact h2) (by with_unfolding_all exact ExprWT.reprog h3 hS) (fun a0 a1 a2 => by with_unfolding_all exact ExprWT.reprog (h4 a0 a1 a2) hS)
  | _, _, .builtin h0 h1 h2, hS =>
    .builtin (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (fun a0 a1 => by with_unfolding_all exact ExprWT.reprog (h2 a0 a1) hS)
  | _, _, .vaArg h0 h1 h2, hS =>
    .vaArg (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact ExprWT.reprog h2 hS)
  | _, _, .compoundLit h0 h1 h2 h3 h4 h5 h6, hS =>
    .compoundLit (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact h2) (by with_unfolding_all exact h3) (by with_unfolding_all exact h4) (by with_unfolding_all exact h5) (fun a0 a1 => by with_unfolding_all exact InitStepWT.reprog (h6 a0 a1) hS)
  | _, _, .stmtExpr h0 h1 h2 h3 h4 h5, hS =>
    .stmtExpr (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact h2) (by with_unfolding_all exact h3) (by with_unfolding_all exact StmtsWT.reprog h4 hS) (fun a0 a1 => by with_unfolding_all exact ExprWT.reprog (h5 a0 a1) hS)
  | _, _, .atomicLoad h0 h1 h2, hS =>
    .atomicLoad (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact ExprWT.reprog h2 hS)
  | _, _, .atomicStore h0 h1 h2 h3 h4, hS =>
    .atomicStore (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (fun hc => h2 ((ConstWithin.withTypes_iff q).1 hc)) (by with_unfolding_all exact ExprWT.reprog h3 hS) (by with_unfolding_all exact ExprWT.reprog h4 hS)
  | _, _, .atomicExchange h0 h1 h2 h3 h4, hS =>
    .atomicExchange (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (fun hc => h2 ((ConstWithin.withTypes_iff q).1 hc)) (by with_unfolding_all exact ExprWT.reprog h3 hS) (by with_unfolding_all exact ExprWT.reprog h4 hS)
  | _, _, .atomicRMW h0 h1 h2 h3 h4, hS =>
    .atomicRMW (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (fun hc => h2 ((ConstWithin.withTypes_iff q).1 hc)) (by with_unfolding_all exact ExprWT.reprog h3 hS) (by with_unfolding_all exact ExprWT.reprog h4 hS)
  | _, _, .atomicCompareExchange h0 h1 h2 h3 h4 h5 h6, hS =>
    .atomicCompareExchange (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (fun hc => h2 ((ConstWithin.withTypes_iff q).1 hc)) (fun hc => h3 ((ConstWithin.withTypes_iff q).1 hc)) (by with_unfolding_all exact ExprWT.reprog h4 hS) (by with_unfolding_all exact ExprWT.reprog h5 hS) (by with_unfolding_all exact ExprWT.reprog h6 hS)
  | _, _, .atomicFence h0 h1, hS =>
    .atomicFence (by with_unfolding_all exact h0) (by with_unfolding_all exact h1)
  | _, _, .atomicSignalFence h0 h1, hS =>
    .atomicSignalFence (by with_unfolding_all exact h0) (by with_unfolding_all exact h1)
theorem InitStepWT.reprog {q : Program} : ∀ {Γ : Env} {O : CType} {s : InitStep}, InitStepWT Γ O s →
    SymsExtend Γ.prog q → InitStepWT (Γ.reprog q) O s
  | _, _, _, .store h0 h1, hS =>
    .store (by with_unfolding_all exact h0) (by with_unfolding_all exact ExprWT.reprog h1 hS)
  | _, _, _, .zero h0, hS =>
    .zero (by with_unfolding_all exact h0)
  | _, _, _, .string h0, hS =>
    .string (by with_unfolding_all exact h0)
theorem StmtWT.reprog {q : Program} : ∀ {Γ : Env} {s : Stmt}, StmtWT Γ s →
    SymsExtend Γ.prog q → StmtWT (Γ.reprog q) s
  | _, _, .expr h0 h1, hS =>
    .expr (by with_unfolding_all exact h0) (by with_unfolding_all exact ExprWT.reprog h1 hS)
  | _, _, .init h0 h1 h2 h3 h4, hS =>
    .init (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact h2) (by with_unfolding_all exact h3) (fun a0 a1 => by with_unfolding_all exact InitStepWT.reprog (h4 a0 a1) hS)
  | _, _, .block h0 h1, hS =>
    .block (by with_unfolding_all exact h0) (by with_unfolding_all exact StmtsWT.reprog h1 hS)
  | _, _, .ite h0 h1 h2 h3, hS =>
    .ite (by with_unfolding_all exact h0) (by with_unfolding_all exact ExprWT.reprog h1 hS) (by with_unfolding_all exact StmtWT.reprog h2 hS) (by with_unfolding_all exact StmtWT.reprog h3 hS)
  | _, _, .while h0 h1 h2, hS =>
    .while (by with_unfolding_all exact h0) (by with_unfolding_all exact ExprWT.reprog h1 hS) (by with_unfolding_all exact StmtWT.reprog h2 hS)
  | _, _, .doWhile h0 h1 h2, hS =>
    .doWhile (by with_unfolding_all exact h0) (by with_unfolding_all exact ExprWT.reprog h1 hS) (by with_unfolding_all exact StmtWT.reprog h2 hS)
  | _, _, .«for» h0 h1 h2 h3, hS =>
    .«for» (by with_unfolding_all exact h0) (fun a0 a1 => by with_unfolding_all exact ExprWT.reprog (h1 a0 a1) hS) (fun a0 a1 => by with_unfolding_all exact ExprWT.reprog (h2 a0 a1) hS) (by with_unfolding_all exact StmtWT.reprog h3 hS)
  | _, _, .switch h0 h1 h2 h3 h4, hS =>
    .switch (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact ExprWT.reprog h2 hS) (CasesOK.reprog h3) (by with_unfolding_all exact StmtWT.reprog h4 hS)
  | _, _, .case h0 h1 h2 h3 h4, hS =>
    .case (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact h2) (by with_unfolding_all exact h3) (by with_unfolding_all exact StmtWT.reprog h4 hS)
  | _, _, .default h0 h1, hS =>
    .default (by with_unfolding_all exact h0) (by with_unfolding_all exact StmtWT.reprog h1 hS)
  | _, _, .label h0, hS =>
    .label (by with_unfolding_all exact StmtWT.reprog h0 hS)
  | _, _, .goto h0 h1, hS =>
    .goto (by with_unfolding_all exact h0) (by with_unfolding_all exact h1)
  | _, _, .computedGoto h0 h1, hS =>
    .computedGoto (by with_unfolding_all exact h0) (by with_unfolding_all exact ExprWT.reprog h1 hS)
  | _, _, .«break» h0 h1, hS =>
    .«break» (by with_unfolding_all exact h0) (by with_unfolding_all exact h1)
  | _, _, .«continue» h0 h1, hS =>
    .«continue» (by with_unfolding_all exact h0) (by with_unfolding_all exact h1)
  | _, _, .retNone h0 h1, hS =>
    .retNone (by with_unfolding_all exact h0) (by with_unfolding_all exact h1)
  | _, _, .retSome h0 h1 h2 h3 h4, hS =>
    .retSome (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact h2) (by with_unfolding_all exact h3) (by with_unfolding_all exact ExprWT.reprog h4 hS)
  | _, _, .null, hS =>
    .null
  | _, _, .vlaExit h0 h1 h2 h3, hS =>
    .vlaExit (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact h2) (by with_unfolding_all exact StmtWT.reprog h3 hS)
  | _, _, .asm h0 h1 h2 h3, hS =>
    .asm (AsmOK.reprog hS h0) (fun a0 a1 => by with_unfolding_all exact ExprWT.reprog (h1 a0 a1) hS) (fun x hx hc => h2 x hx ((ConstWithin.withTypes_iff q).1 hc)) (fun a0 a1 => by with_unfolding_all exact ExprWT.reprog (h3 a0 a1) hS)
  | _, _, .pragma, hS =>
    .pragma
theorem StmtsWT.reprog {q : Program} : ∀ {Γ : Env} {ss : List Stmt}, StmtsWT Γ ss →
    SymsExtend Γ.prog q → StmtsWT (Γ.reprog q) ss
  | _, _, .nil h0, hS =>
    .nil (by with_unfolding_all exact h0)
  | _, _, .free h0 h1, hS =>
    .free (by with_unfolding_all exact h0) (by with_unfolding_all exact h1)
  | _, _, .cons h0 h1, hS =>
    .cons (by with_unfolding_all exact StmtWT.reprog h0 hS) (by with_unfolding_all exact StmtsWT.reprog h1 hS)
  | _, _, .bound h0 h1 h2 h3 h4 h5 h6 h7, hS =>
    .bound (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact h2) (by with_unfolding_all exact h3) (by with_unfolding_all exact h4) (by with_unfolding_all exact h5) (by with_unfolding_all exact ExprWT.reprog h6 hS) (by with_unfolding_all exact StmtsWT.reprog h7 hS)
  | _, _, .alloc h0 h1 h2 h3 h4 h5 h6 h7 h8 h9, hS =>
    .alloc (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact h2) (by with_unfolding_all exact h3) (by with_unfolding_all exact h4) (by with_unfolding_all exact h5) (by with_unfolding_all exact h6) (by with_unfolding_all exact h7) (by with_unfolding_all exact ExprWT.reprog h8 hS) (by with_unfolding_all exact StmtsWT.reprog h9 hS)
  | _, _, .vmDecl h0 h1 h2 h3 h4 h5, hS =>
    .vmDecl (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact h2) (by with_unfolding_all exact h3) (by with_unfolding_all exact h4) (by with_unfolding_all exact StmtsWT.reprog h5 hS)
  | _, _, .vmStatic h0 h1 h2 h3 h4 h5 h6 h7, hS =>
    .vmStatic (hS.globals.subset h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact h2) (by with_unfolding_all exact h3) (by with_unfolding_all exact h4) (by with_unfolding_all exact h5) (Compatible.withTypes q h6) (by with_unfolding_all exact StmtsWT.reprog h7 hS)
end

theorem or_mono {a b a' b' : Bool} (h : (a || b) = true) (ha : a = true → a' = true)
    (hb : b = true → b' = true) : (a' || b') = true := by
  simp only [Bool.or_eq_true] at h ⊢
  exact h.imp ha hb

mutual
theorem Expr.takesLabel_mono {P Q : String → String → Bool} (hPQ : ∀ f l, P f l = true → Q f l = true) : ∀ e : Expr, e.takesLabel P = true → e.takesLabel Q = true
  | .mk n _ _ _, h => ExprNode.takesLabel_mono hPQ n h
theorem ExprNode.takesLabel_mono {P Q : String → String → Bool} (hPQ : ∀ f l, P f l = true → Q f l = true) : ∀ n : ExprNode, n.takesLabel P = true → n.takesLabel Q = true
  | .labelAddr f l, h => hPQ f l h
  | .var _, h | .intConst _, h | .floatConst _, h | .complexConst .., h | .stringLit _, h
  | .sizeofType .., h | .alignofType .., h | .atomicFence _, h | .atomicSignalFence _, h => h
  | .vlaSizeof _ e, h | .conv _ e _ _ _, h | .unary _ _ e, h | .logNot e, h | .deref e _, h | .addrOf e, h
  | .member e _ _, h | .bitField e _ _, h | .complexPart _ e, h | .incDec _ _ e _ _ _, h
  | .ptrIncDec _ _ e _, h | .vaArg e, h | .atomicLoad e _ _, h => Expr.takesLabel_mono hPQ e h
  | .arith _ _ a b _, h | .cmp _ _ a b _, h | .ptrAdd a b _ _, h | .ptrDiff a b _, h | .logAnd a b, h
  | .logOr a b, h | .comma a b, h | .assign a b, h | .compoundAssign _ _ a b _ _ _ _, h
  | .ptrCompoundAssign a b _ _, h | .intPtrAddAssign a b _ _, h | .atomicStore a b _ _, h
  | .atomicExchange a b _ _, h | .atomicRMW _ a b _ _, h | .vlaBoundExpr _ a b, h
  | .vmPtrIncDec _ _ a b, h =>
    or_mono h (Expr.takesLabel_mono hPQ a) (Expr.takesLabel_mono hPQ b)
  | .cond a b c, h | .atomicCompareExchange a b c _ _ _ _ _, h | .vmPtrAdd a b c _, h
  | .vmPtrDiff a b c, h | .vmPtrCompoundAssign a b c _, h =>
    or_mono h (or_mono · (Expr.takesLabel_mono hPQ a) (Expr.takesLabel_mono hPQ b)) (Expr.takesLabel_mono hPQ c)
  | .call f ⟨args⟩ _ _, h => or_mono h (Expr.takesLabel_mono hPQ f) (Expr.takesLabelL_mono hPQ args)
  | .builtin _ ⟨args⟩ _ _, h => Expr.takesLabelL_mono hPQ args h
  | .compoundLit _ ⟨steps⟩, h => InitStep.takesLabelL_mono hPQ steps h
  | .stmtExpr _ ⟨body⟩ v, h => or_mono h (Stmt.takesLabelL_mono hPQ body) (Expr.takesLabelO_mono hPQ v)
theorem Expr.takesLabelO_mono {P Q : String → String → Bool} (hPQ : ∀ f l, P f l = true → Q f l = true) : ∀ o : Option Expr, Expr.takesLabelO P o = true → Expr.takesLabelO Q o = true
  | none, h => h
  | some e, h => Expr.takesLabel_mono hPQ e h
theorem Expr.takesLabelL_mono {P Q : String → String → Bool} (hPQ : ∀ f l, P f l = true → Q f l = true) : ∀ es : List Expr, Expr.takesLabelL P es = true → Expr.takesLabelL Q es = true
  | [], h => h
  | e :: es, h => or_mono h (Expr.takesLabel_mono hPQ e) (Expr.takesLabelL_mono hPQ es)
theorem InitStep.takesLabelL_mono {P Q : String → String → Bool} (hPQ : ∀ f l, P f l = true → Q f l = true) :
    ∀ ss : List InitStep, InitStep.takesLabelL P ss = true → InitStep.takesLabelL Q ss = true
  | [], h => h
  | .store _ v :: ss, h => or_mono h (Expr.takesLabel_mono hPQ v) (InitStep.takesLabelL_mono hPQ ss)
  | .zero _ :: ss, h | .string .. :: ss, h => InitStep.takesLabelL_mono hPQ ss h
theorem Stmt.takesLabel_mono {P Q : String → String → Bool} (hPQ : ∀ f l, P f l = true → Q f l = true) : ∀ s : Stmt, s.takesLabel P = true → s.takesLabel Q = true
  | .expr e, h | .computedGoto e, h | .vlaBound _ e, h | .vlaAlloc _ e _, h => Expr.takesLabel_mono hPQ e h
  | .init _ ⟨steps⟩, h => InitStep.takesLabelL_mono hPQ steps h
  | .block _ ⟨body⟩, h => Stmt.takesLabelL_mono hPQ body h
  | .ite c a b, h =>
    or_mono h (or_mono · (Expr.takesLabel_mono hPQ c) (Stmt.takesLabel_mono hPQ a)) (Stmt.takesLabel_mono hPQ b)
  | .while c s, h | .switch c s, h => or_mono h (Expr.takesLabel_mono hPQ c) (Stmt.takesLabel_mono hPQ s)
  | .doWhile s c, h => or_mono h (Stmt.takesLabel_mono hPQ s) (Expr.takesLabel_mono hPQ c)
  | .for c st s _, h =>
    or_mono h (or_mono · (Expr.takesLabelO_mono hPQ c) (Expr.takesLabelO_mono hPQ st)) (Stmt.takesLabel_mono hPQ s)
  | .case _ _ s, h | .default s, h | .label _ s, h | .vlaExit _ s, h => Stmt.takesLabel_mono hPQ s h
  | .ret e, h => Expr.takesLabelO_mono hPQ e h
  | .goto _, h | .break, h | .continue, h | .null, h | .vlaFree _, h | .vmDecl _, h | .vmStatic .., h
  | .pragma _, h => h
  | .asm _ ⟨outs⟩ ⟨ins⟩, h => or_mono h (Expr.takesLabelL_mono hPQ outs) (Expr.takesLabelL_mono hPQ ins)
theorem Stmt.takesLabelL_mono {P Q : String → String → Bool} (hPQ : ∀ f l, P f l = true → Q f l = true) : ∀ ss : List Stmt, Stmt.takesLabelL P ss = true → Stmt.takesLabelL Q ss = true
  | [], h => h
  | s :: ss, h => or_mono h (Stmt.takesLabel_mono hPQ s) (Stmt.takesLabelL_mono hPQ ss)
end

/-! ## Functions and objects -/

theorem ParamsOK.reprog {t : Target} {p : Program} (q : Program) {f : FunctionDecl} {b : FunctionBody}
    (h : ParamsOK t p f b) : ParamsOK t (withTypes q p) f b :=
  ⟨fun hp => ⟨(h.1 hp).1, fun pq hm => Compatible.withTypes q ((h.1 hp).2 pq hm)⟩,
    by with_unfolding_all exact h.2⟩

theorem FunctionWT.reprog {t : Target} {p q : Program} {f : FunctionDecl} (h : FunctionWT t p f)
    (hS : SymsExtend p q) : FunctionWT t (withTypes q p) f :=
  ⟨by with_unfolding_all exact h.type, h.bodyIsDef, fun b hb =>
    let hb := h.body b hb
    { namesUnique := hb.namesUnique
      varTypes := by with_unfolding_all exact hb.varTypes
      regVars := by with_unfolding_all exact hb.regVars
      params := ParamsOK.reprog q hb.params
      labelsUnique := hb.labelsUnique
      bindersUnique := hb.bindersUnique
      isBlock := hb.isBlock
      forInits := hb.forInits
      bufferForms := hb.bufferForms
      body := by with_unfolding_all exact StmtWT.reprog hb.body hS }⟩

/-- The objects `q` adds to `p`'s are not named constants (`constInit`):
none is a `const` object with an initialiser. A static initialiser may
read a named constant (`namedInit`), so one that `q` adds could change
the value of an address constant of `p`'s. -/
def ConstsExtend (p q : Program) : Prop :=
  ∀ g ∈ q.globals.toList.drop p.globals.size, (g.type.quals.const && g.init.isSome) = false

theorem SymsExtend.threadLocalSymbols {p q : Program} (hS : SymsExtend p q) :
    threadLocalSymbols (withTypes q p) = threadLocalSymbols p := by
  have hg := prefix_drop hS.globals
  simp only [Check.threadLocalSymbols, withTypes_globals]
  have hn : (q.globals.toList.drop p.globals.toList.length).filter (·.threadLocal) = [] :=
    List.filter_eq_nil_iff.2 fun g hm => by
      simpa using (hS.newGlobals g (by rwa [Array.length_toList] at hm)).1
  rw [← hg, List.filter_append, List.map_append, hn]
  simp

theorem SymsExtend.weakUndefinedSymbols {p q : Program} (hS : SymsExtend p q) :
    weakUndefinedSymbols (withTypes q p) = weakUndefinedSymbols p := by
  have hg := prefix_drop hS.globals
  have hf := prefix_drop hS.functions
  simp only [Check.weakUndefinedSymbols, withTypes_globals, withTypes_functions]
  have hn1 : (q.globals.toList.drop p.globals.toList.length).filter (fun g => g.attrs.weak &&
      g.status == .declaration && g.attrs.aliasOf.isNone) = [] :=
    List.filter_eq_nil_iff.2 fun g hm h' =>
      Bool.false_ne_true ((hS.newGlobals g (by rwa [Array.length_toList] at hm)).2.symm.trans h')
  have hn2 : (q.functions.toList.drop p.functions.toList.length).filter (fun f => f.attrs.weak &&
      f.attrs.aliasOf.isNone && (f.definition == .none || f.definition == .inlineOnly)) = [] :=
    List.filter_eq_nil_iff.2 fun f hm h' =>
      Bool.false_ne_true ((hS.newFunctions f (by rwa [Array.length_toList] at hm)).symm.trans h')
  rw [← hg, ← hf, List.filter_append, List.filter_append, List.map_append, List.map_append, hn1, hn2]
  simp

set_option smartUnfolding false in
theorem GlobalWT.reprog {t : Target} {p q : Program} {g : GlobalVar} (h : GlobalWT t p g)
    (hS : SymsExtend p q) (hc : ConstsExtend p q) : GlobalWT t (withTypes q p) g := by
  have hp : ptrVal t (withTypes q p) true = ptrVal t p true :=
    ptrVal_withTypes hS.weakUndefined fun _ => namedInit_withTypes (hS.constInit hc)
  have e0 : ptrTruth t (withTypes q p) = ptrTruth t p := by
    funext a; unfold ptrTruth; rw [hp]
  have e1 : scalarWrites t (withTypes q p) = scalarWrites t p := by
    funext T pos e; unfold scalarWrites; rw [hp, e0]; with_unfolding_all rfl
  have e2 : bitFieldInit t (withTypes q p) = bitFieldInit t p := by
    funext base m bf x; unfold bitFieldInit; rw [hp, e0]; with_unfolding_all rfl
  have e3 : typedWrites._f t (withTypes q p) = typedWrites._f t p := by
    funext a b; delta typedWrites._f; rw [e1, e2]; with_unfolding_all rfl
  have e4 : structWrites._f t (withTypes q p) = structWrites._f t p := by
    funext a b; delta structWrites._f; rw [e2]
  have e5 : arrayWrites._f t (withTypes q p) = arrayWrites._f t p := by
    funext a b; delta arrayWrites._f; with_unfolding_all rfl
  have e6 : typedWrites t (withTypes q p) = typedWrites t p := by
    funext a b c; delta typedWrites; rw [e3, e4, e5]
  have hga : ∀ T gi, GlobalInitAgrees t p T gi → GlobalInitAgrees t (withTypes q p) T gi := by
    intro T gi h
    unfold GlobalInitAgrees InitAgrees FlexInitAgrees typedContents at h ⊢
    rw [e6]
    with_unfolding_all exact h
  have htl := hS.threadLocalSymbols
  have hwk := hS.weakUndefinedSymbols
  refine ⟨by with_unfolding_all exact h.type, h.initIsDef, by with_unfolding_all exact h.complete,
    fun gi hgi => ⟨hga _ _ (h.init gi hgi).1, fun e he => ?_⟩, fun gi hgi it hit => ?_,
    fun gi hgi e he => ?_, h.tlsModel, h.common, h.nocommon, h.notVM⟩
  · exact ExprWT.reprog (Γ := Env.global t p) ((h.init gi hgi).2 e he) hS
  · have := h.noThreadLocalAddr gi hgi it hit
    unfold addrNotThreadLocal at this ⊢
    rw [htl]
    exact this
  · have := h.scalarAddrs gi hgi e he
    simp only [Bool.and_eq_true] at this ⊢
    refine ⟨?_, ?_⟩
    · unfold scalarAddrsOK at this ⊢
      rw [htl, hwk, hp]
      exact this.1
    · unfold staticLabelsOK at this ⊢
      simp only [Bool.not_eq_true'] at this ⊢
      refine Bool.eq_false_iff.2 fun hx => Bool.false_ne_true (this.2.symm.trans ?_)
      refine Expr.takesLabel_mono (Q := fun f l => !(g.linkage == .none && match g.labelOwner with
          | some n => Check.funHasLabel p f l (some n)
          | none => false)) (fun f l => ?_) e hx
      cases g.labelOwner with
      | none => simp
      | some n =>
        cases h2 : Check.funHasLabel p f l (some n)
        · simp [h2]
        · simp [h2, hS.funHasLabel h2]

/-! ## Extension -/

/-- `q` extends `p` (issue #273): the same type tables (composites, enums
and embedder builtins), and symbol tables that extend `p`'s
(`SymsExtend`). Then each function well typed in `p` is well typed in
`q` (`FunctionWT.extend`), and so is each object if `q` adds no named
constant (`GlobalWT.extend`, `ConstsExtend`). -/
structure Extends (p q : Program) : Prop extends SymsExtend p q where
  composites : q.composites = p.composites
  enums : q.enums = p.enums
  builtins : q.builtins = p.builtins

/-- `p ≤ q`: `q` extends `p` (`Extends`). -/
instance : LE Program := ⟨Extends⟩

theorem Extends.withTypes_eq {p q : Program} (h : p ≤ q) : withTypes q p = q := by
  have h1 := h.composites; have h2 := h.enums; have h3 := h.builtins
  unfold withTypes
  rw [← h1, ← h2, ← h3]

/-- **Monotonicity of `WellTyped`'s judgement of functions.** -/
theorem FunctionWT.extend {t : Target} {p q : Program} {f : FunctionDecl} (h : FunctionWT t p f)
    (hx : p ≤ q) : FunctionWT t q f :=
  hx.withTypes_eq ▸ FunctionWT.reprog h hx.toSymsExtend

/-- **Monotonicity of `WellTyped`'s judgement of objects**, where `q` adds
no named constant. -/
theorem GlobalWT.extend {t : Target} {p q : Program} {g : GlobalVar} (h : GlobalWT t p g)
    (hx : p ≤ q) (hc : ConstsExtend p q) : GlobalWT t q g :=
  hx.withTypes_eq ▸ GlobalWT.reprog h hx.toSymsExtend hc

/-! ## The check -/

/-- Whether `l` is a prefix of `l'`, by `f`. -/
def prefixBy {α : Type} (f : α → α → Bool) : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => f a b && prefixBy f as bs

theorem prefixBy_sound {α : Type} {f : α → α → Bool} (hf : ∀ a b, f a b = true → a = b) :
    ∀ l l' : List α, prefixBy f l l' = true → l <+: l'
  | [], l', _ => List.nil_prefix
  | _ :: _, [], h => absurd h Bool.false_ne_true
  | a :: as, b :: bs, h => by
    simp only [prefixBy, Bool.and_eq_true] at h
    exact List.cons_prefix_cons.2 ⟨hf a b h.1, prefixBy_sound hf as bs h.2⟩

/-- The check of `p ≤ q`, by reduction (`extends_of_check`). Arrays are
compared through their lists, which the kernel walks once (`arrayDecEq`),
so the check takes time linear in the two programs. -/
def checkExtends (p q : Program) : Bool :=
  listSame Composite.same q.composites.toList p.composites.toList &&
    decide (q.enums.toList = p.enums.toList) && decide (q.builtins.toList = p.builtins.toList) &&
    prefixBy GlobalVar.same p.globals.toList q.globals.toList &&
    prefixBy FunctionDecl.same p.functions.toList q.functions.toList &&
    prefixBy (fun a b => decide (a = b)) p.strings.toList q.strings.toList &&
    prefixBy GlobalVar.same p.sharedGlobals.toList q.sharedGlobals.toList &&
    prefixBy FunctionDecl.same p.sharedFunctions.toList q.sharedFunctions.toList &&
    (q.globals.toList.drop p.globals.size).all (fun g => !g.threadLocal && !weakGlobal g) &&
    (q.functions.toList.drop p.functions.size).all (fun f => !weakFunction f)

theorem extends_of_check {p q : Program} (h : checkExtends p q = true) : p ≤ q := by
  simp only [checkExtends, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, he⟩, hb⟩, hg⟩, hf⟩, hs⟩, hsg⟩, hsf⟩, hng⟩, hnf⟩ := h
  exact { globals := prefixBy_sound GlobalVar.same_sound _ _ hg
          functions := prefixBy_sound FunctionDecl.same_sound _ _ hf
          strings := prefixBy_sound (fun _ _ h => of_decide_eq_true h) _ _ hs
          sharedGlobals := prefixBy_sound GlobalVar.same_sound _ _ hsg
          sharedFunctions := prefixBy_sound FunctionDecl.same_sound _ _ hsf
          newGlobals := fun g hm => by simpa using hng g hm
          newFunctions := hnf
          composites := Array.toList_inj.1 (listSame_sound Composite.same_sound _ _ hc)
          enums := Array.toList_inj.1 he
          builtins := Array.toList_inj.1 hb }

/-- The check of `ConstsExtend p q`, by reduction. -/
def checkConstsExtend (p q : Program) : Bool :=
  (q.globals.toList.drop p.globals.size).all fun g => !(g.type.quals.const && g.init.isSome)

theorem constsExtend_of_check {p q : Program} (h : checkConstsExtend p q = true) : ConstsExtend p q :=
  fun g hm => by
    have := List.all_eq_true.1 h g hm
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at this
    simp only [Bool.and_eq_false_iff]
    exact this

/-! ## Parts

A consumer proves the parts of a header program `p` once (`GlobalsFrom t p 0`
and so on, `Check.Parts`), and for a unit `q` with `p ≤ q`, those of `q`
from the end of `p`'s lists; these assemble the parts of `q`. -/

theorem AllFrom.extend {α : Type} {P Q : α → Prop} (hPQ : ∀ x, P x → Q x) {l l' : List α}
    (hl : l <+: l') (hp : AllFrom P l 0) {i : Nat} (hi : l.length = i) (hq : AllFrom Q l' i) :
    AllFrom Q l' 0 := by
  intro x hx
  rw [List.drop_zero, ← prefix_drop hl, List.mem_append] at hx
  rcases hx with hx | hx
  · exact hPQ x (hp.all x hx)
  · exact hq x (hi ▸ hx)

variable {t : Target} {p q : Program}

theorem globalsFrom_extend (hx : p ≤ q) (hc : ConstsExtend p q) (hp : GlobalsFrom t p 0) {i : Nat}
    (hi : p.globals.size = i) (hq : GlobalsFrom t q i) : GlobalsFrom t q 0 :=
  AllFrom.extend (fun _ h => h.extend hx hc) hx.globals hp (by simpa using hi) hq

theorem functionsFrom_extend (hx : p ≤ q) (hp : FunctionsFrom t p 0) {i : Nat}
    (hi : p.functions.size = i) (hq : FunctionsFrom t q i) : FunctionsFrom t q 0 :=
  AllFrom.extend (fun _ h => h.extend hx) hx.functions hp (by simpa using hi) hq

theorem sharedGlobalsFrom_extend (hx : p ≤ q) (hc : ConstsExtend p q) (hp : SharedGlobalsFrom t p 0)
    {i : Nat} (hi : p.sharedGlobals.size = i) (hq : SharedGlobalsFrom t q i) : SharedGlobalsFrom t q 0 :=
  AllFrom.extend (fun _ h => h.extend hx hc) hx.sharedGlobals hp (by simpa using hi) hq

theorem sharedFunctionsFrom_extend (hx : p ≤ q) (hp : SharedFunctionsFrom t p 0) {i : Nat}
    (hi : p.sharedFunctions.size = i) (hq : SharedFunctionsFrom t q i) : SharedFunctionsFrom t q 0 :=
  AllFrom.extend (fun _ h => h.extend hx) hx.sharedFunctions hp (by simpa using hi) hq

/-- **`WellTyped` of a unit `q` extending a header program `p`**, from the
parts of `p` (proved once, for every unit) and the parts of `q` after the
end of `p`'s lists. -/
theorem wellTyped_of_extends (hx : p ≤ q) (hc : ConstsExtend p q)
    (hF : checkProgramFacts t q = true)
    (hg : GlobalsFrom t p 0) (hf : FunctionsFrom t p 0)
    (hsg : SharedGlobalsFrom t p 0) (hsf : SharedFunctionsFrom t p 0)
    (hg' : GlobalsFrom t q p.globals.size) (hf' : FunctionsFrom t q p.functions.size)
    (hsg' : SharedGlobalsFrom t q p.sharedGlobals.size)
    (hsf' : SharedFunctionsFrom t q p.sharedFunctions.size) : WellTyped t q :=
  wellTyped_of_parts hF (globalsFrom_extend hx hc hg rfl hg') (functionsFrom_extend hx hf rfl hf')
    (sharedGlobalsFrom_extend hx hc hsg rfl hsg') (sharedFunctionsFrom_extend hx hsf rfl hsf')

end LeanCFrontend.Check
