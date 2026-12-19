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
  | _, _, .conv h0 h1 h2 h3 h4, hS =>
    .conv (by with_unfolding_all exact h0) (by with_unfolding_all exact h1) (by with_unfolding_all exact h2) (by with_unfolding_all exact h3) (by with_unfolding_all exact ExprWT.reprog h4 hS)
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

end LeanCFrontend.Check
