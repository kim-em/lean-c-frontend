/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Check.Checker
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

/-!
# Soundness of the checker

`checkWellTyped_sound : checkWellTyped t p = .ok () → WellTyped t p`.

The proof follows the checker: the local condition of each node is decided
by its specification's `Decidable` instance; the indexes of the checker's
context (`Ctx`) are related to the specification's environment by
`Ctx.Valid`; and the recursion over expressions and statements is mirrored
by a mutual structural recursion.
-/

namespace LeanCFrontend.Check

open LeanCFrontend.Ast
open scoped List

/-! ## The `Except` plumbing -/

@[simp] theorem bind_ok {ε} (x y : Except ε Unit) :
    (do x; y) = (Except.ok () : Except ε Unit) ↔ x = .ok () ∧ y = .ok () := by
  cases x <;> simp [bind, Except.bind]

theorem map_const_bind {ε β} (x : Except ε Unit) (b : β) (k : β → Except ε Unit) :
    ((x.map fun _ => b) >>= k) = (do x; k b) := by
  cases x <;> rfl

@[simp] theorem req_ok : req b l m = .ok () ↔ b = true := by
  cases b <;> simp [req, failAt]

@[simp] theorem reqL_ok : reqL b l m = .ok () ↔ b = true := by
  cases b <;> simp [reqL, failAt]

@[simp] theorem failAt_ne : failAt l m ≠ .ok () := by simp [failAt]

@[simp] theorem failAt_eq_ok : (failAt l m = .ok ()) ↔ False := by simp [failAt]

theorem forAllL_ok {f : α → Check} : ∀ {l : List α}, forAllL f l = .ok () → ∀ x ∈ l, f x = .ok ()
  | [], _ => by simp
  | x :: xs, h => by
    simp only [forAllL, bind_ok] at h
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h.1
    · exact forAllL_ok h.2 y hy

/-! ## Sets and maps -/

theorem insertFresh_spec : ∀ (s : KSet) (l : List String) (s' : KSet),
    insertFresh s l = some s' →
    l.Nodup ∧ (∀ x ∈ l, s.contains x = false) ∧ ∀ y, s'.contains y = true ↔ (y ∈ l ∨ s.contains y = true)
  | s, [], s', h => by
    simp only [insertFresh, Option.some.injEq] at h
    subst h; simp
  | s, x :: xs, s', h => by
    simp only [insertFresh] at h
    split at h
    · simp at h
    next hx =>
      obtain ⟨h1, h2, h3⟩ := insertFresh_spec _ xs s' h
      refine ⟨List.nodup_cons.2 ⟨?_, h1⟩, ?_, ?_⟩
      · intro hm
        have := h2 x hm
        simp [KSet.contains_insert] at this
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · simpa using hx
        · have := h2 y hy
          simp only [KSet.contains_insert, Bool.or_eq_false_iff] at this
          exact this.2
      · intro y
        rw [h3]
        simp only [KSet.contains_insert, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
        constructor
        · rintro (h | rfl | h) <;> simp_all
        · rintro ((rfl | h) | h) <;> simp_all

theorem foldInsert_get {β α : Type} (key : α → String) (val : α → β) :
    ∀ (l : List α) (m : KMap β) (k : String) (v : β),
    (l.foldl (fun m x => m.insert (key x) (val x)) m)[k]? = some v →
    (∃ x ∈ l, key x = k ∧ val x = v) ∨ m[k]? = some v
  | [], m, k, v, h => by simpa using h
  | x :: xs, m, k, v, h => by
    simp only [List.foldl_cons] at h
    rcases foldInsert_get key val xs _ k v h with ⟨y, hy, h1, h2⟩ | h
    · exact .inl ⟨y, List.mem_cons_of_mem _ hy, h1, h2⟩
    · rw [KMap.getElem?_insert] at h
      split at h
      next he =>
        simp only [beq_iff_eq, Option.some.injEq] at he h
        exact .inl ⟨x, List.mem_cons_self .., he, h⟩
      · exact .inr h

/-- `x` is what the symbol index records of the symbol `s` of one of
`gs`, `fs` and `ss`: the summary of an object or function of that symbol
(`GlobalVar.toSym`, `FunctionDecl.toSym`), or of a string literal
(`StringData.toSym`). -/
def SymIn (gs : List GlobalVar) (fs : List FunctionDecl) (ss : List StringData) (s : String) : Sym → Prop
  | .global σ => ∃ g ∈ gs, g.toSym = σ ∧ g.symbol = s
  | .function σ => ∃ f ∈ fs, f.toSym = σ ∧ f.symbol = s
  | .string σ => ∃ sd ∈ ss, sd.toSym = σ ∧ sd.symbol = s

/-- What the symbol index records. -/
def SymOK (p : Program) (s : String) : Sym → Prop :=
  SymIn p.globals.toList p.functions.toList p.strings.toList s

theorem SymIn.append {gs gs' : List GlobalVar} {fs fs' : List FunctionDecl} {ss ss' : List StringData}
    {s : String} : {x : Sym} → SymIn gs fs ss s x → SymIn (gs ++ gs') (fs ++ fs') (ss ++ ss') s x
  | .global _, ⟨g, hm, h⟩ => ⟨g, List.mem_append_left _ hm, h⟩
  | .function _, ⟨f, hm, h⟩ => ⟨f, List.mem_append_left _ hm, h⟩
  | .string _, ⟨sd, hm, h⟩ => ⟨sd, List.mem_append_left _ hm, h⟩

theorem SymIn.append_left {gs gs' : List GlobalVar} {fs fs' : List FunctionDecl} {ss ss' : List StringData}
    {s : String} : {x : Sym} → SymIn gs' fs' ss' s x → SymIn (gs ++ gs') (fs ++ fs') (ss ++ ss') s x
  | .global _, ⟨g, hm, h⟩ => ⟨g, List.mem_append_right _ hm, h⟩
  | .function _, ⟨f, hm, h⟩ => ⟨f, List.mem_append_right _ hm, h⟩
  | .string _, ⟨sd, hm, h⟩ => ⟨sd, List.mem_append_right _ hm, h⟩

theorem insertSyms_ok (m : KMap Sym) (gs : List GlobalVar) (fs : List FunctionDecl) (ss : List StringData)
    (s : String) (x : Sym) (h : (insertSyms m gs fs ss)[s]? = some x) :
    SymIn gs fs ss s x ∨ m[s]? = some x := by
  unfold insertSyms at h
  rcases foldInsert_get (fun sd : StringData => sd.symbol) (fun sd => Sym.string sd.toSym) _ _ s x h
    with ⟨sd, hm, h1, rfl⟩ | h
  · exact .inl ⟨sd, hm, rfl, h1⟩
  rcases foldInsert_get (fun f : FunctionDecl => f.symbol) (fun f => Sym.function f.toSym) _ _ s x h with ⟨f, hm, h1, rfl⟩ | h
  · exact .inl ⟨f, hm, rfl, h1⟩
  rcases foldInsert_get (fun g : GlobalVar => g.symbol) (fun g => Sym.global g.toSym) _ _ s x h with ⟨g, hm, h1, rfl⟩ | h
  · exact .inl ⟨g, hm, rfl, h1⟩
  · exact .inr h

theorem buildSyms_ok (p : Program) (s : String) (x : Sym) (h : (buildSyms p)[s]? = some x) :
    SymOK p s x := by
  rcases insertSyms_ok _ _ _ _ s x h with h | h
  · exact h
  · simp at h

/-- `x` is what the index of the other names records of the name `n` of
one of `gs` and `fs`. -/
def SharedIn (gs : List GlobalVar) (fs : List FunctionDecl) (n : String) : Sym → Prop
  | .global σ => ∃ g ∈ gs, g.toSym = σ ∧ g.name = n
  | .function σ => ∃ f ∈ fs, f.toSym = σ ∧ f.name = n
  | .string _ => False

/-- What the index of the other names of the symbols records. -/
def SharedOK (p : Program) (n : String) : Sym → Prop :=
  SharedIn p.sharedGlobals.toList p.sharedFunctions.toList n

theorem SharedIn.append {gs gs' : List GlobalVar} {fs fs' : List FunctionDecl} {n : String} :
    {x : Sym} → SharedIn gs fs n x → SharedIn (gs ++ gs') (fs ++ fs') n x
  | .global _, ⟨g, hm, h⟩ => ⟨g, List.mem_append_left _ hm, h⟩
  | .function _, ⟨f, hm, h⟩ => ⟨f, List.mem_append_left _ hm, h⟩

theorem SharedIn.append_left {gs gs' : List GlobalVar} {fs fs' : List FunctionDecl} {n : String} :
    {x : Sym} → SharedIn gs' fs' n x → SharedIn (gs ++ gs') (fs ++ fs') n x
  | .global _, ⟨g, hm, h⟩ => ⟨g, List.mem_append_right _ hm, h⟩
  | .function _, ⟨f, hm, h⟩ => ⟨f, List.mem_append_right _ hm, h⟩

theorem insertShared_ok (m : KMap Sym) (gs : List GlobalVar) (fs : List FunctionDecl)
    (n : String) (x : Sym) (h : (insertShared m gs fs)[n]? = some x) :
    SharedIn gs fs n x ∨ m[n]? = some x := by
  unfold insertShared at h
  rcases foldInsert_get (fun f : FunctionDecl => f.name) (fun f => Sym.function f.toSym) _ _ n x h with ⟨f, hm, h1, rfl⟩ | h
  · exact .inl ⟨f, hm, rfl, h1⟩
  rcases foldInsert_get (fun g : GlobalVar => g.name) (fun g => Sym.global g.toSym) _ _ n x h with ⟨g, hm, h1, rfl⟩ | h
  · exact .inl ⟨g, hm, rfl, h1⟩
  · exact .inr h

theorem buildShared_ok (p : Program) (n : String) (x : Sym) (h : (buildShared p)[n]? = some x) :
    SharedOK p n x := by
  rcases insertShared_ok _ _ _ n x h with h | h
  · exact h
  · simp at h

theorem buildVars_ok (vs : List LocalVar) (n : String) (v : LocalVar)
    (h : (buildVars vs)[n]? = some v) : v ∈ vs ∧ v.name = n := by
  unfold buildVars at h
  rcases foldInsert_get (·.name) id _ _ n v h with ⟨w, hm, h1, rfl⟩ | h
  · exact ⟨hm, h1⟩
  · simp at h

/-! ## Contexts -/

/-- A table that marks every composite one of whose members has a `const`
part. -/
abbrev ConstStable (p : Program) (T : Array Bool) : Prop :=
  ∀ (c : Nat) (C : Composite), p.composites[c]? = some C →
    (C.members.toList.any fun m => constTyB T m.type) = true →
    T[c]? = some true

theorem constTyB_of {p : Program} {T : Array Bool} (hT : ConstStable p T) :
    ∀ {q : QualType}, ConstWithin p q → constTyB T q = true
  | .mk ty qs w, .const hq => by
    simp only [QualType.quals] at hq
    unfold constTyB; simp [hq]
  | .mk ty qs w, .elem hty h' => by
    simp only [QualType.ty] at hty
    subst hty
    unfold constTyB constCTyB; simp [constTyB_of hT h']
  | .mk ty qs w, .member (c := c) (m := m) hty hC hm h' => by
    simp only [QualType.ty] at hty
    subst hty
    have h1 := constTyB_of hT h'
    have h2 := hT c _ hC (List.any_eq_true.2 ⟨m, hm, h1⟩)
    unfold constTyB constCTyB; simp [h2]
  | .mk ty qs w, .atomic (b := b) hty h' => by
    simp only [QualType.ty] at hty
    subst hty
    have h1 := constTyB_of hT h'
    unfold constTyB at h1
    simp only [Bool.false_or] at h1
    unfold constTyB constCTyB; simp [h1]

theorem not_constWithin {p : Program} {T : Array Bool} (hT : ConstStable p T) {q : QualType}
    (h : constTyB T q = false) : ¬ ConstWithin p q := fun hc => by
  rw [constTyB_of hT hc] at h; simp at h

theorem stable_of_fixed {p : Program} {T : Array Bool} (h : constStep p T = T) :
    ConstStable p T := by
  intro c C hC hany
  rw [← h]
  simp only [constStep, Array.getElem?_map, hC, Option.map_some]
  rw [← Array.any_toList]
  simp [hany]

theorem constTable_stable (p : Program) : ConstStable p (constTable p) := by
  simp only [constTable]
  split
  next he => exact stable_of_fixed (beq_iff_eq.1 he)
  next =>
    intro c C hC _
    have hc : c < p.composites.size := by
      rcases Nat.lt_or_ge c p.composites.size with h | h
      · exact h
      · simp [Array.getElem?_eq_none h] at hC
    simp [hc]

/-- The checker's indexes describe the specification's environment. -/
structure Ctx.Valid (C : Ctx) : Prop where
  syms : ∀ s x, C.syms[s]? = some x → SymOK C.env.prog s x
  shared : ∀ n x, C.shared[n]? = some x → SharedOK C.env.prog n x
  vars : ∀ n v, C.vars[n]? = some v → v ∈ C.env.vars ∧ v.name = n
  scope : ∀ x, C.scope.contains x = true ↔ x ∈ C.env.scope
  blockSet : ∀ x, C.blockSet.contains x = true ↔ x ∈ C.env.blockLocals
  labels : ∀ x, C.labels.contains x = true ↔ x ∈ C.env.labels.map Prod.fst
  labelsNodup : (C.env.labels.map Prod.fst).Nodup
  consts : ConstStable C.env.prog C.consts
  labelLive : ∀ n T, C.labelLive[n]? = some T → (n, T) ∈ C.env.labels

theorem localsFresh_spec {C : Ctx} (hC : C.Valid) {locals : Array String} {sc}
    (h : localsFresh C locals = some sc) :
    BlockLocalsOK C.env locals ∧ ∀ y, sc.contains y = true ↔ y ∈ locals.toList ++ C.env.scope := by
  unfold localsFresh at h
  split at h
  next hall =>
    obtain ⟨h1, h2, h3⟩ := insertFresh_spec _ _ _ h
    refine ⟨⟨h1, fun x hx => ⟨?_, ?_⟩⟩, ?_⟩
    · intro hs
      have := h2 x hx
      rw [(hC.scope x).2 hs] at this
      simp at this
    · have := List.all_eq_true.1 hall x hx
      split at this
      next v hv => exact ⟨v, (hC.vars x v hv).1, (hC.vars x v hv).2, this⟩
      · simp at this
    · intro y
      rw [h3, hC.scope, List.mem_append]
  · simp at h

/-! ## Facts used by the rules -/

theorem leavesB_sound {Γ : Env} {T : Live} {fs : List String}
    (h : leavesB Γ.vmLive T fs = true) : LeavesOK Γ T fs := by
  simp only [leavesB, decide_eq_true_eq] at h
  obtain ⟨_, h1, h2⟩ := h
  refine ⟨Γ.vmLive.take (Γ.vmLive.length - T.length), ?_, h2.symm⟩
  have := List.take_append_drop (Γ.vmLive.length - T.length) Γ.vmLive
  rw [h1] at this
  exact this.symm

theorem vmPtrAddB_sound {Γ : Env} {ptr idx sz : Expr} {T : QualType} {cat : ValueCat}
    (h : vmPtrAddB Γ ptr idx sz T cat = true) : VMPtrAddOK Γ ptr idx sz T cat := by
  simp only [vmPtrAddB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h9⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  split at h9
  next q hq => exact ⟨q, hq, h9⟩
  · simp at h9

theorem sizedPointeeB_sound {Γ : Env} {ty : CType} (h : sizedPointeeB Γ ty = true) :
    SizedPointee Γ ty := by
  cases ty <;> simp [sizedPointeeB] at h
  exact ⟨_, rfl, h⟩

theorem pointeeSizeB_sound {Γ : Env} {sz : Expr} {ty : CType} (h : pointeeSizeB Γ sz ty = true) :
    ∃ q, ty = .pointer q ∧ vlaSizeB Γ.target Γ.prog q.ty sz = true := by
  cases ty <;> simp [pointeeSizeB] at h
  exact ⟨_, rfl, h⟩

theorem vmPointeeSizeB_sound {Γ : Env} {sz : Expr} {ty : CType} (h : vmPointeeSizeB Γ sz ty = true) :
    VMPointeeSize Γ ty sz := by
  cases ty <;> simp [vmPointeeSizeB] at h
  exact ⟨_, rfl, h.1, h.2⟩

theorem linkedTagCompatTy_spec {p : Program} {a b : CType} (h : p.linkedTagCompatTy a b = true) :
    ∃ i j, a = .composite i ∧ b = .composite j ∧ p.linkedTagCompat i j = true := by
  cases a <;> cases b <;> simp only [Program.linkedTagCompatTy, Bool.false_eq_true] at h
  exact ⟨_, _, rfl, rfl, h⟩

theorem compatB_sound_aux (t : Target) (p : Program) : ∀ (n : Nat),
    (∀ (a b : CType), sizeOf a < n → compatB t p a b = true → Compatible t p a b) ∧
    (∀ (ps qs : List QualType), sizeOf ps < n → compatParamsB t p ps qs = true →
      ParamsCompatible t p ps qs)
  | 0 => ⟨fun _ _ hn _ => absurd hn (Nat.not_lt_zero _),
          fun _ _ hn _ => absurd hn (Nat.not_lt_zero _)⟩
  | n + 1 => by
    have ih := compatB_sound_aux t p n
    refine ⟨fun a b hn h => ?_, fun ps qs hn h => ?_⟩
    · unfold compatB at h
      split at h
      · exact .enumInt (of_decide_eq_true h)
      · exact .intEnum (of_decide_eq_true h)
      · rename_i x xq _ y yq _
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact .pointer h.1 (ih.1 x y (by simp at hn; omega) h.2)
      · rename_i x xq _ l y yq _ m
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact .array h.1.1 (ih.1 x y (by simp at hn; omega) h.1.2) h.2
      · rename_i x xs _ y ys _
        rcases Bool.or_eq_true_iff.1 h with h1 | h1
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          obtain ⟨rfl, h2⟩ := h1
          exact .atomic (ih.1 x y (by simp at hn; omega) h2)
        · obtain ⟨i, j, rfl, rfl, h2⟩ := linkedTagCompatTy_spec h1
          exact .atomicLinkedTag h2
      · rename_i r rq _ ps v pr r' rq' _ qs v' pr'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hq, hr⟩, h⟩ := h
        have hr := ih.1 r r' (by simp at hn; omega) hr
        cases pr <;> cases pr' <;> simp only [Bool.and_eq_true, decide_eq_true_eq,
          Bool.not_eq_true', List.all_eq_true] at h
        · exact .funOld hq hr
        · obtain ⟨rfl, h⟩ := h
          exact .funOldProto hq hr h
        · obtain ⟨rfl, h⟩ := h
          exact .funProtoOld hq hr h
        · obtain ⟨rfl, h⟩ := h
          exact .funProto hq hr (ih.2 ps qs (by simp at hn; omega) h)
      · rcases Bool.or_eq_true_iff.1 h with h1 | h1
        · exact .same ((eqEraseC_iff _ _).1 (eqEraseK_eq _ _ ▸ h1))
        · obtain ⟨i, j, rfl, rfl, h2⟩ := linkedTagCompatTy_spec h1
          exact .linkedTag h2
    · match ps, qs, h with
      | [], [], _ => exact .nil
      | .mk a aq aw :: as, .mk b bq bw :: bs, h =>
        simp only [compatParamsB, Bool.and_eq_true] at h
        exact .cons (ih.1 a b (by simp at hn; omega) h.1) (ih.2 as bs (by simp at hn; omega) h.2)

theorem compatB_sound (t : Target) (p : Program) (a b : CType) (h : compatB t p a b = true) :
    Compatible t p a b :=
  (compatB_sound_aux t p _).1 a b (Nat.lt_succ_self _) h

theorem rangesDisjoint_sound (rs : List (Int × Int)) (h : rangesDisjointB rs = true) :
    rs.Pairwise fun a b => a.2 < b.1 ∨ b.2 < a.1 := by
  simp only [rangesDisjointB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem casesOK_of (Γ : Env) (cs : List (CaseLabel × Live))
    (h : (rangesDisjointB (cs.filterMap (·.1.range?)) &&
      decide ((cs.filter (·.1 = .dflt)).length ≤ 1)) = true)
    (hv : (cs.all fun c => decide (c.2 = Γ.vmLive)) = true) : CasesOK Γ cs := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [List.all_eq_true, decide_eq_true_eq] at hv
  exact ⟨rangesDisjoint_sound _ h.1, h.2, hv⟩

/-! ## Context updates -/

theorem Ctx.Valid.enterLoop {C : Ctx} (h : C.Valid) : ({ C with env := C.env.enterLoop } : Ctx).Valid :=
  ⟨h.syms, h.shared, h.vars, h.scope, h.blockSet, h.labels, h.labelsNodup, h.consts, h.labelLive⟩

theorem Ctx.Valid.enterSwitch {C : Ctx} (h : C.Valid) (k : IntKind) :
    ({ C with env := C.env.enterSwitch k } : Ctx).Valid :=
  ⟨h.syms, h.shared, h.vars, h.scope, h.blockSet, h.labels, h.labelsNodup, h.consts, h.labelLive⟩

theorem Ctx.Valid.enterBlock {C : Ctx} (h : C.Valid) {locals : Array String} {sc}
    (hs : ∀ y, sc.contains y = true ↔ y ∈ locals.toList ++ C.env.scope) :
    ({ C with env := C.env.enterBlock locals, scope := sc, blockSet := .ofList locals.toList } : Ctx).Valid :=
  ⟨h.syms, h.shared, h.vars, hs, fun x => by simp [Env.enterBlock, KSet.contains_ofList], h.labels,
    h.labelsNodup, h.consts, h.labelLive⟩

theorem Ctx.Valid.after {C : Ctx} (h : C.Valid) (s : Stmt) :
    ({ C with env := C.env.after s } : Ctx).Valid :=
  ⟨h.syms, h.shared, h.vars, h.scope, h.blockSet, h.labels, h.labelsNodup, h.consts, h.labelLive⟩

theorem Ctx.Valid.frees {C : Ctx} (h : C.Valid) (fs : List String) :
    ({ C with env := { C.env with frees := fs } } : Ctx).Valid :=
  ⟨h.syms, h.shared, h.vars, h.scope, h.blockSet, h.labels, h.labelsNodup, h.consts, h.labelLive⟩

theorem labelLive_insert {C : Ctx} (h : C.Valid) (new : List (String × Live)) :
    ∀ n T, (new.foldl (fun m x => m.insert x.1 x.2) C.labelLive)[n]? = some T →
      (n, T) ∈ new ++ C.env.labels := by
  intro n T hn
  rcases foldInsert_get (·.1) (·.2) new C.labelLive n T hn with ⟨x, hx, h1, h2⟩ | hn
  · subst h1; subst h2; exact List.mem_append_left _ hx
  · exact List.mem_append_right _ (h.labelLive n T hn)

theorem labels_fresh {C : Ctx} (h : C.Valid) {new : List (String × Live)} {ls}
    (hl : insertFresh C.labels (new.map Prod.fst) = some ls) :
    (new.map Prod.fst ++ C.env.labels.map Prod.fst).Nodup ∧
    ∀ y, ls.contains y = true ↔ y ∈ (new ++ C.env.labels).map Prod.fst := by
  obtain ⟨h1, h2, h3⟩ := insertFresh_spec _ _ _ hl
  refine ⟨List.nodup_append.2 ⟨h1, h.labelsNodup, ?_⟩, ?_⟩
  · intro a ha b hb hab
    subst hab
    have := h2 a ha
    rw [(h.labels a).2 hb] at this
    simp at this
  · intro y
    rw [h3, h.labels, List.map_append, List.mem_append]

theorem ptrPairCompat_sound (t : Target) (p : Program) (x y : CType)
    (h : ptrPairCompat t p x y = true) : PointeesCompatible t p x y := by
  cases x <;> cases y <;> simp [ptrPairCompat] at h
  exact compatB_sound _ _ _ _ h

theorem paramsOKB_sound (t : Target) (p : Program) (S : TypeMemo.Cache (tyDag t p))
    (f : FunctionDecl) (b : FunctionBody)
    (h : paramsOKB t p S f b = true) : ParamsOK t p f b := by
  simp only [paramsOKB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    beq_iff_eq, List.all_eq_true, tyOKE_eq, and_assoc] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun hp => ?_, fun pa hm => ?_⟩
  rotate_left
  · obtain ⟨ha, hb, hc⟩ := h2 pa hm
    exact ⟨ha, hb, (outerBoundOK_entryBoundsIf t p b hm) ▸ hc⟩
  rcases h1 with h1 | ⟨hs, ha⟩
  · simp [h1] at hp
  · exact ⟨hs, fun pq hm => compatB_sound _ _ _ _ (ha pq hm)⟩

/-! ## Expressions and statements -/

mutual

theorem checkExpr_sound : ∀ (C : Ctx), C.Valid → ∀ (e : Expr), checkExpr C e = .ok () →
    ExprWT C.env e
  | C, hC, .mk (.var (.local n)) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    obtain ⟨hc, h⟩ := h
    split at h
    next v hv =>
      simp only [req_ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hcat, hn, hT⟩, hs⟩ := h
      exact .varLocal hc hcat (hs.imp (hC.scope n).1 id) (hC.vars n v hv).1 hn hT
    · simp at h
  | C, hC, .mk (.var (.global s)) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    obtain ⟨hc, h⟩ := h
    split at h
    next g hg =>
      simp only [req_ok, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨g', hm, rfl, -⟩ := hC.syms s _ hg
      exact .varGlobal hc h.1.1 hm h.1.2.1 h.1.2.2 (compatB_sound _ _ _ _ h.2)
    next f hf =>
      simp only [req_ok, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨f', hm, rfl, -⟩ := hC.syms s _ hf
      exact .varFunction hc h.1.1 hm h.1.2.1 h.1.2.2 (compatB_sound _ _ _ _ h.2)
    · simp at h
  | C, hC, .mk (.var (.global s (some n))) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    obtain ⟨hc, h⟩ := h
    split at h
    next g o hg ho =>
      simp only [req_ok, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨g', hm, rfl, -⟩ := hC.shared n _ hg
      obtain ⟨o', ho', -, hos⟩ := hC.syms s _ ho
      exact .varSharedGlobal hc h.1.1 hm h.1.2.1 h.1.2.2.1 ⟨o', ho', hos⟩ h.1.2.2.2
        (compatB_sound _ _ _ _ h.2)
    next f o hf ho =>
      simp only [req_ok, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨f', hm, rfl, -⟩ := hC.shared n _ hf
      obtain ⟨o', ho', -, hos⟩ := hC.syms s _ ho
      exact .varSharedFunction hc h.1.1 hm h.1.2.1 h.1.2.2.1 ⟨o', ho', hos⟩ h.1.2.2.2
        (compatB_sound _ _ _ _ h.2)
    · simp at h
  | C, hC, .mk (.intConst v) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .intConst h.1 h.2
  | C, hC, .mk (.sizeofType A v _) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .sizeofType h.1 h.2
  | C, hC, .mk (.alignofType A v _) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .alignofType h.1 h.2
  | C, hC, .mk (.vlaSizeof A sz) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .vlaSizeof h.1 h.2.1 (checkExpr_sound C hC sz h.2.2)
  | C, hC, .mk (.floatConst b) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .floatConst h.1 h.2
  | C, hC, .mk (.complexConst re im) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .complexConst h.1 h.2
  | C, hC, .mk (.complexPart im x) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .complexPart h.1 h.2.1 (checkExpr_sound C hC x h.2.2)
  | C, hC, .mk (.stringLit s) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    obtain ⟨hc, h⟩ := h
    split at h
    next sd hsd =>
      simp only [req_ok, decide_eq_true_eq] at h
      obtain ⟨sd', hm, rfl, hs⟩ := hC.syms s _ hsd
      exact .stringLit hc h.1 hm hs (StringSym.typeOK_toSym.1 h.2.2)
    · simp at h
  | C, hC, .mk (.conv k x fc _ rp) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .conv h.1 h.2.1.1 h.2.1.2 h.2.2.1 h.2.2.2.1 (checkExpr_sound C hC x h.2.2.2.2)
  | C, hC, .mk (.unary op k x) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .unary h.1 h.2.1 (checkExpr_sound C hC x h.2.2)
  | C, hC, .mk (.logNot x) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .logNot h.1 h.2.1 (checkExpr_sound C hC x h.2.2)
  | C, hC, .mk (.arith op k l r _) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .arith h.1 h.2.1 (checkExpr_sound C hC l h.2.2.1) (checkExpr_sound C hC r h.2.2.2)
  | C, hC, .mk (.cmp op k l r _) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .cmp h.1 h.2.1 (checkExpr_sound C hC l h.2.2.1) (checkExpr_sound C hC r h.2.2.2)
  | C, hC, .mk (.ptrAdd ptr idx sz sub) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .ptrAdd h.1 h.2.1 (checkExpr_sound C hC ptr h.2.2.1) (checkExpr_sound C hC idx h.2.2.2)
  | C, hC, .mk (.ptrDiff l r sz) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hc, ⟨⟨h1, h2, h3, h4, h5, h5', h6⟩, hm⟩, hl, hr⟩ := h
    exact .ptrDiff hc ⟨h1, h2, h3, h4, h5, h5', h6, ptrPairCompat_sound _ _ _ _ hm⟩
      (checkExpr_sound C hC l hl) (checkExpr_sound C hC r hr)
  | C, hC, .mk (.vmPtrAdd ptr idx sz sub) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    obtain ⟨hc, hok, hp, hi, hs⟩ := h
    exact .vmPtrAdd hc (vmPtrAddB_sound hok) (checkExpr_sound C hC ptr hp)
      (checkExpr_sound C hC idx hi) (checkExpr_sound C hC sz hs)
  | C, hC, .mk (.vmPtrDiff l r sz) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨hc, ⟨⟨⟨⟨⟨h1, h2, h3, h4⟩, hl'⟩, hr'⟩, hm⟩, hsz⟩, hl, hr, hs⟩ := h
    have hq : ∃ q, (l.ty.ty = .pointer q ∨ r.ty.ty = .pointer q) ∧
        vlaSizeB C.env.target C.env.prog q.ty sz = true := by
      rcases hsz with hsz | hsz
      · obtain ⟨q, hq, hq'⟩ := pointeeSizeB_sound hsz
        exact ⟨q, .inl hq, hq'⟩
      · obtain ⟨q, hq, hq'⟩ := pointeeSizeB_sound hsz
        exact ⟨q, .inr hq, hq'⟩
    exact .vmPtrDiff hc ⟨h1, h2, h3, h4, sizedPointeeB_sound hl', sizedPointeeB_sound hr',
        ptrPairCompat_sound _ _ _ _ hm, hq⟩
      (checkExpr_sound C hC l hl) (checkExpr_sound C hC r hr) (checkExpr_sound C hC sz hs)
  | C, hC, .mk (.logAnd l r) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .logAnd h.1 h.2.1 (checkExpr_sound C hC l h.2.2.1) (checkExpr_sound C hC r h.2.2.2)
  | C, hC, .mk (.logOr l r) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .logOr h.1 h.2.1 (checkExpr_sound C hC l h.2.2.1) (checkExpr_sound C hC r h.2.2.2)
  | C, hC, .mk (.cond c a b) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .cond h.1 h.2.1 (checkExpr_sound C hC c h.2.2.1) (checkExpr_sound C hC a h.2.2.2.1)
      (checkExpr_sound C hC b h.2.2.2.2)
  | C, hC, .mk (.comma l r) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .comma h.1 h.2.1 (checkExpr_sound C hC l h.2.2.1) (checkExpr_sound C hC r h.2.2.2)
  | C, hC, .mk (.deref x sub) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .deref h.1 h.2.1 (checkExpr_sound C hC x h.2.2)
  | C, hC, .mk (.addrOf x) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    exact .addrOf h.1 h.2.1.1 h.2.1.2 (checkExpr_sound C hC x h.2.2)
  | C, hC, .mk (.labelAddr f l) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .labelAddr h.1 h.2
  | C, hC, .mk (.member x c i) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .member h.1 h.2.1 (checkExpr_sound C hC x h.2.2)
  | C, hC, .mk (.bitField x c i) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .bitField h.1 h.2.1 (checkExpr_sound C hC x h.2.2)
  | C, hC, .mk (.assign l r) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    obtain ⟨hc, ⟨hok, hcw⟩, hl, hr⟩ := h
    exact .assign hc hok (not_constWithin hC.consts hcw) (checkExpr_sound C hC l hl) (checkExpr_sound C hC r hr)
  | C, hC, .mk (.compoundAssign op k l r ct toC fromC _) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    obtain ⟨hc, ⟨hok, hcw⟩, hl, hr⟩ := h
    exact .compoundAssign hc hok (not_constWithin hC.consts hcw) (checkExpr_sound C hC l hl)
      (checkExpr_sound C hC r hr)
  | C, hC, .mk (.ptrCompoundAssign l idx sz sub) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    obtain ⟨hc, ⟨hok, hcw⟩, hl, hr⟩ := h
    exact .ptrCompoundAssign hc hok (not_constWithin hC.consts hcw) (checkExpr_sound C hC l hl)
      (checkExpr_sound C hC idx hr)
  | C, hC, .mk (.intPtrAddAssign l q sz fromC) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    obtain ⟨hc, ⟨hok, hcw⟩, hl, hr⟩ := h
    exact .intPtrAddAssign hc hok (not_constWithin hC.consts hcw) (checkExpr_sound C hC l hl)
      (checkExpr_sound C hC q hr)
  | C, hC, .mk (.incDec pre inc l k ct _) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    obtain ⟨hc, ⟨hok, hcw⟩, hl⟩ := h
    exact .incDec hc hok (not_constWithin hC.consts hcw) (checkExpr_sound C hC l hl)
  | C, hC, .mk (.ptrIncDec pre inc l sz) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    obtain ⟨hc, ⟨hok, hcw⟩, hl⟩ := h
    exact .ptrIncDec hc hok (not_constWithin hC.consts hcw) (checkExpr_sound C hC l hl)
  | C, hC, .mk (.vmPtrCompoundAssign l idx sz sub) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    obtain ⟨hc, ⟨⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hsz⟩, hcw⟩, hl, hi, hs⟩ := h
    exact .vmPtrCompoundAssign hc ⟨h1, h2, h3, h4, h5, h6, h7, h8, vmPointeeSizeB_sound hsz⟩
      (not_constWithin hC.consts hcw) (checkExpr_sound C hC l hl) (checkExpr_sound C hC idx hi)
      (checkExpr_sound C hC sz hs)
  | C, hC, .mk (.vmPtrIncDec pre inc l sz) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    obtain ⟨hc, ⟨⟨⟨h1, h2, h3, h4⟩, hsz⟩, hcw⟩, hl, hs⟩ := h
    exact .vmPtrIncDec hc ⟨h1, h2, h3, h4, vmPointeeSizeB_sound hsz⟩ (not_constWithin hC.consts hcw)
      (checkExpr_sound C hC l hl) (checkExpr_sound C hC sz hs)
  | C, hC, .mk (.vlaBoundExpr b e rest) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    obtain ⟨hc, h⟩ := h
    split at h
    next v hv =>
      simp only [bind_ok, req_ok, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hs, hok⟩, he, hr⟩ := h
      exact .vlaBoundExpr hc ((hC.scope b).1 hs) (hC.vars b v hv).1 hok
        (checkExpr_sound C hC e he) (checkExpr_sound C hC rest hr)
    · simp at h
  | C, hC, .mk (.call fn ⟨args⟩ ft g) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .call h.1 h.2.1 h.2.2.1 (checkExpr_sound C hC fn h.2.2.2.1) (checkArgs_sound C hC args h.2.2.2.2)
  | C, hC, .mk (.builtin b ⟨args⟩ name _) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .builtin h.1 h.2.1 (checkExprs_sound C hC args h.2.2)
  | C, hC, .mk (.vaArg ap) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .vaArg h.1 h.2.1 (checkExpr_sound C hC ap h.2.2)
  | C, hC, .mk (.compoundLit n ⟨init⟩) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    obtain ⟨hc, h⟩ := h
    split at h
    next v hv =>
      simp only [bind_ok, req_ok, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hcat, hn, hT⟩, hs⟩, hsteps⟩ := h
      exact .compoundLit hc hcat ((hC.scope n).1 hs) (hC.vars n v hv).1 hn hT
        (checkSteps_sound C hC v.type.ty loc init hsteps)
    · simp at h
  | C, hC, .mk (.atomicLoad x o _) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .atomicLoad h.1 h.2.1 (checkExpr_sound C hC x h.2.2)
  | C, hC, .mk (.atomicStore x v o _) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    obtain ⟨hc, ⟨hok, hcw⟩, hx, hv⟩ := h
    exact .atomicStore hc hok (not_constWithin hC.consts hcw) (checkExpr_sound C hC x hx)
      (checkExpr_sound C hC v hv)
  | C, hC, .mk (.atomicExchange x v o _) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    obtain ⟨hc, ⟨hok, hcw⟩, hx, hv⟩ := h
    exact .atomicExchange hc hok (not_constWithin hC.consts hcw) (checkExpr_sound C hC x hx)
      (checkExpr_sound C hC v hv)
  | C, hC, .mk (.atomicRMW op x v old o) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    obtain ⟨hc, ⟨hok, hcw⟩, hx, hv⟩ := h
    exact .atomicRMW hc hok (not_constWithin hC.consts hcw) (checkExpr_sound C hC x hx)
      (checkExpr_sound C hC v hv)
  | C, hC, .mk (.atomicCompareExchange x e d weak s f _ _) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    obtain ⟨hc, ⟨⟨hok, hcx⟩, hce⟩, hx, he, hd⟩ := h
    exact .atomicCompareExchange hc hok (not_constWithin hC.consts hcx)
      (not_constWithin hC.consts hce) (checkExpr_sound C hC x hx) (checkExpr_sound C hC e he)
      (checkExpr_sound C hC d hd)
  | C, hC, .mk (.atomicFence o) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .atomicFence h.1 h.2
  | C, hC, .mk (.atomicSignalFence o) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .atomicSignalFence h.1 h.2
  | C, hC, .mk (.stmtExpr locals ⟨body⟩ value) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    obtain ⟨hc, hv, h⟩ := h
    split at h
    next sc hsc =>
      obtain ⟨hlocals, hscope⟩ := localsFresh_spec hC hsc
      split at h
      next ls hls =>
        simp only [bind_ok] at h
        obtain ⟨hfresh, hlab⟩ := labels_fresh hC hls
        have hC' : Ctx.Valid { C with env := C.env.enterStmtExpr locals ⟨body⟩, scope := sc, blockSet := .ofList locals.toList, labels := ls, labelLive := (labelsOf C.env.vmLive body).foldl (fun m x => m.insert x.1 x.2) C.labelLive } :=
          ⟨hC.syms, hC.shared, hC.vars, hscope, fun x => by simp [Env.enterStmtExpr, KSet.contains_ofList], hlab, (List.map_append ..) ▸ hfresh, hC.consts,
            labelLive_insert hC _⟩
        exact .stmtExpr hc hv hlocals hfresh (checkStmts_sound _ hC' loc body h.1)
          (checkOptExpr_sound _ hC' value h.2)
      · simp at h
    · simp at h

theorem checkExprs_sound : ∀ (C : Ctx), C.Valid → ∀ (es : List Expr), checkExprs C es = .ok () →
    ∀ e ∈ es, ExprWT C.env e
  | _, _, [], _ => by simp
  | C, hC, e :: es, h => by
    simp only [checkExprs, bind_ok] at h
    have h1 := checkExpr_sound C hC e h.1
    have h2 := checkExprs_sound C hC es h.2
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · exact h2 x hx

theorem checkArgs_sound : ∀ (C : Ctx), C.Valid → ∀ (es : List Expr), checkArgs C es = .ok () →
    ∀ e ∈ es, e.isVaArgPack = false → ExprWT C.env e.argOperand
  | _, _, [], _ => by simp
  | C, hC, .mk n T cat loc :: es, h => by
    intro a ha
    cases n
    case conv k x fc fe rp =>
      by_cases hk : k = .toTransparentUnion
      · subst hk
        simp only [checkArgs, ite_true, bind_ok] at h
        rcases List.mem_cons.1 ha with rfl | ha
        · exact fun _ => checkExpr_sound C hC x h.1
        · exact checkArgs_sound C hC es h.2 a ha
      · simp only [checkArgs, hk, ite_false, bind_ok] at h
        rcases List.mem_cons.1 ha with rfl | ha
        · have : (Expr.mk (.conv k x fc fe rp) T cat loc).argOperand = .mk (.conv k x fc fe rp) T cat loc := by
            cases k <;> simp_all [Expr.argOperand]
          rw [this]; exact fun _ => checkExpr_sound C hC _ h.1
        · exact checkArgs_sound C hC es h.2 a ha
    all_goals
      simp only [checkArgs] at h
      rcases List.mem_cons.1 ha with rfl | ha
      · intro hp
        simp only [hp, Bool.false_eq_true, ite_false, bind_ok] at h
        exact checkExpr_sound C hC _ h.1
      · apply checkArgs_sound C hC es _ a ha
        first
          | (simp only [bind_ok] at h; exact h.2)
          | (split at h
             · exact h
             · simp only [bind_ok] at h; exact h.2)

theorem checkOptExpr_sound : ∀ (C : Ctx), C.Valid → ∀ (o : Option Expr), checkOptExpr C o = .ok () →
    ∀ e, o = some e → ExprWT C.env e
  | _, _, none, _ => by simp
  | C, hC, some e, h => by
    simp only [checkOptExpr] at h
    intro x hx
    cases hx
    exact checkExpr_sound C hC e h

theorem checkOptCond_sound : ∀ (C : Ctx), C.Valid → ∀ (o : Option Expr), checkOptCond C o = .ok () →
    ∀ c, o = some c → CondExprOK C.env c ∧ ExprWT C.env c
  | _, _, none, _ => by simp
  | C, hC, some c, h => by
    simp only [checkOptCond, bind_ok, req_ok, decide_eq_true_eq] at h
    have := checkExpr_sound C hC c h.2
    intro x hx
    cases hx
    exact ⟨h.1, this⟩

theorem checkStep_sound : ∀ (C : Ctx), C.Valid → ∀ (O : CType) (loc : SrcPos) (s : InitStep),
    checkStep C O loc s = .ok () → InitStepWT C.env O s
  | C, hC, O, loc, .store path v, h => by
    simp only [checkStep, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .store h.1 (checkExpr_sound C hC v h.2)
  | C, hC, O, loc, .zero path, h => by
    simp only [checkStep, req_ok] at h
    exact .zero h
  | C, hC, O, loc, .string path units count, h => by
    simp only [checkStep, req_ok, decide_eq_true_eq] at h
    exact .string h

theorem checkSteps_sound : ∀ (C : Ctx), C.Valid → ∀ (O : CType) (loc : SrcPos) (ss : List InitStep),
    checkSteps C O loc ss = .ok () → ∀ s ∈ ss, InitStepWT C.env O s
  | _, _, _, _, [], _ => by simp
  | C, hC, O, loc, s :: ss, h => by
    simp only [checkSteps, bind_ok] at h
    have h1 := checkStep_sound C hC O loc s h.1
    have h2 := checkSteps_sound C hC O loc ss h.2
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · exact h2 x hx

theorem checkStmt_sound : ∀ (C : Ctx), C.Valid → ∀ (loc : SrcPos) (s : Stmt),
    checkStmt C loc s = .ok () → StmtWT C.env s
  | C, hC, loc, .expr e, h => by
    simp only [checkStmt, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .expr h.1 (checkExpr_sound C hC e h.2)
  | C, hC, loc, .init n ⟨steps⟩, h => by
    simp only [checkStmt] at h
    split at h
    next v hv =>
      simp only [bind_ok, req_ok, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hn, hs⟩, hb⟩, hsteps⟩ := h
      exact .init ((hC.scope n).1 hs) ((hC.blockSet n).1 hb) (hC.vars n v hv).1 hn (checkSteps_sound C hC _ loc steps hsteps)
    · simp at h
  | C, hC, loc, .block locals ⟨body⟩, h => by
    simp only [checkStmt] at h
    split at h
    next sc hsc =>
      obtain ⟨hlocals, hscope⟩ := localsFresh_spec hC hsc
      exact .block hlocals (checkStmts_sound _ (hC.enterBlock hscope) loc body h)
    · simp at h
  | C, hC, loc, .ite c a b, h => by
    simp only [checkStmt, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .ite h.1 (checkExpr_sound C hC c h.2.1) (checkStmt_sound C hC _ a h.2.2.1)
      (checkStmt_sound C hC _ b h.2.2.2)
  | C, hC, loc, .while c s, h => by
    simp only [checkStmt, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .while h.1 (checkExpr_sound C hC c h.2.1) (checkStmt_sound _ hC.enterLoop _ s h.2.2)
  | C, hC, loc, .doWhile s c, h => by
    simp only [checkStmt, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .doWhile h.1 (checkExpr_sound C hC c h.2.1) (checkStmt_sound _ hC.enterLoop _ s h.2.2)
  | C, hC, loc, .for cnd step s init, h => by
    simp only [checkStmt, bind_ok] at h
    obtain ⟨hcnd, hstep, hs⟩ := h
    have := checkOptCond_sound C hC cnd hcnd
    exact .for (fun c hc => (this c hc).1) (fun c hc => (this c hc).2)
      (checkOptExpr_sound C hC step hstep) (checkStmt_sound _ hC.enterLoop _ s hs)
  | C, hC, loc, .switch e s, h => by
    simp only [checkStmt] at h
    split at h
    next k hk =>
      simp only [bind_ok, req_ok, decide_eq_true_eq] at h
      obtain ⟨hcat, he, hcases, hvm, hs⟩ := h
      exact .switch hcat hk (checkExpr_sound C hC e he) (casesOK_of _ _ hcases (by simpa using hvm))
        (checkStmt_sound _ (hC.enterSwitch k) _ s hs)
    · simp at h
  | C, hC, loc, .case lo hi s, h => by
    simp only [checkStmt] at h
    split at h
    next k hsk =>
      simp only [bind_ok, req_ok, decide_eq_true_eq] at h
      exact .case hsk h.1.1 h.1.2.1 h.1.2.2 (checkStmt_sound C hC loc s h.2)
    · simp at h
  | C, hC, loc, .default s, h => by
    simp only [checkStmt, bind_ok, req_ok] at h
    exact .default h.1 (checkStmt_sound C hC loc s h.2)
  | C, hC, loc, .label n s, h => by
    simp only [checkStmt] at h
    exact .label (checkStmt_sound C hC loc s h)
  | C, hC, loc, .goto n, h => by
    simp only [checkStmt] at h
    split at h
    next T hT =>
      simp only [req_ok] at h
      exact .goto (hC.labelLive n T hT) (leavesB_sound h)
    · simp at h
  | C, hC, loc, .computedGoto e, h => by
    simp only [checkStmt, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .computedGoto h.1 (checkExpr_sound C hC e h.2)
  | C, hC, loc, .break, h => by
    simp only [checkStmt, bind_ok, req_ok] at h
    exact .break h.1 (leavesB_sound h.2)
  | C, hC, loc, .continue, h => by
    simp only [checkStmt, bind_ok, req_ok] at h
    exact .continue h.1 (leavesB_sound h.2)
  | C, hC, loc, .ret none, h => by
    simp only [checkStmt, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .retNone h.1 (leavesB_sound h.2)
  | C, hC, loc, .ret (some e), h => by
    simp only [checkStmt, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .retSome h.1.1 h.1.2.1 h.1.2.2 (leavesB_sound h.2.1) (checkExpr_sound C hC e h.2.2)
  | C, hC, loc, .asm a ⟨outs⟩ ⟨ins⟩, h => by
    simp only [checkStmt, bind_ok, req_ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.not_eq_true'] at h
    obtain ⟨⟨hok, hcw⟩, ho, hi⟩ := h
    exact .asm hok (checkExprs_sound C hC outs ho) (fun x hx => not_constWithin hC.consts (hcw x hx))
      (checkExprs_sound C hC ins hi)
  | C, hC, loc, .null, _ => .null
  | C, hC, loc, .pragma _, _ => .pragma
  | C, hC, loc, .vlaBound .., h => by simp [checkStmt] at h
  | C, hC, loc, .vlaAlloc .., h => by simp [checkStmt] at h
  | C, hC, loc, .vmDecl _, h => by simp [checkStmt] at h
  | C, hC, loc, .vmStatic .., h => by simp [checkStmt] at h
  | C, hC, loc, .vlaFree _, h => by simp [checkStmt] at h
  | C, hC, loc, .vlaExit fs j, h => by
    simp only [checkStmt, bind_ok, req_ok, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, List.isEmpty_iff] at h
    obtain ⟨⟨⟨hfs, hfr⟩, hj⟩, h⟩ := h
    exact .vlaExit hfs hfr hj (checkStmt_sound _ (hC.frees fs.toList) loc j h)

theorem checkStmts_sound : ∀ (C : Ctx), C.Valid → ∀ (loc : SrcPos) (ss : List Stmt),
    checkStmts C loc ss = .ok () → StmtsWT C.env ss
  | C, _, _, [], h => by
    simp only [checkStmts, req_ok] at h
    exact .nil (leavesB_sound h)
  | C, hC, loc, s :: ss, h => by
    unfold checkStmts at h
    split at h
    next fs hfs =>
      obtain ⟨rfl, rfl⟩ := lastFree?_eq hfs
      simp only [req_ok, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
      exact .free (by simpa using h.1) (leavesB_sound h.2)
    next =>
      simp only [bind_ok] at h
      obtain ⟨h1, h2⟩ := h
      rw [Ctx.after_eq] at h2
      have ih := checkStmts_sound _ (hC.after s) loc ss h2
      cases s with
      | vlaBound b e =>
        dsimp only at h1
        split at h1
        next v hv =>
          simp only [bind_ok, req_ok, Bool.and_eq_true, decide_eq_true_eq] at h1
          obtain ⟨⟨hs, hn, hty, hq, hok⟩, he⟩ := h1
          exact .bound ((hC.scope b).1 hs) (hC.vars b v hv).1 hn hty hq hok (checkExpr_sound C hC e he) ih
        · simp at h1
      | vlaAlloc x size align =>
        dsimp only at h1
        split at h1
        next v hv =>
          simp only [bind_ok, req_ok, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
          obtain ⟨⟨⟨⟨⟨⟨hs, hvla⟩, hsz⟩, hn, hal⟩, hbs⟩, hali⟩, he⟩ := h1
          have ha : ∃ a, alignOfTy C.env.target C.env.prog v.type.ty = some a ∧ align % a = 0 := by
            split at hali
            next a ha => exact ⟨a, ha, by simpa using hali⟩
            · simp at hali
          refine .alloc (hC.vars x v hv).1 hn (fun hx => ?_) hvla hsz hal hbs ha
            (checkExpr_sound C hC size he) ih
          rw [← hC.scope x] at hx
          simp [hs] at hx
        · simp at h1
      | vmDecl x =>
        dsimp only at h1
        split at h1
        next v hv =>
          simp only [req_ok, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
          obtain ⟨⟨⟨hs, hvm⟩, hnv⟩, hn⟩ := h1
          exact .vmDecl ((hC.scope x).1 hs) (hC.vars x v hv).1 hn hvm hnv ih
        · simp at h1
      | vmStatic x T =>
        dsimp only at h1
        split at h1
        next g hg =>
          simp only [req_ok, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
          obtain ⟨⟨⟨⟨⟨hs, hl⟩, hvm⟩, hnv⟩, hbs⟩, hc⟩ := h1
          obtain ⟨g', hm, rfl, -⟩ := hC.syms x _ hg
          exact .vmStatic hm hs hl hvm hnv hbs
            (compatB_sound C.env.target C.env.prog _ _ hc) ih
        · simp at h1
      | _ => exact .cons (checkStmt_sound C hC loc _ h1) ih

end

/-! ## Declarations and programs -/

/-! ## Contents without sorting -/

theorem runsAsc_perm : ∀ (run out l : List Write), runsAsc run out l ~ run ++ out ++ l
  | run, out, [] => by
    simp only [runsAsc, List.append_nil]
    exact (List.reverse_perm run).append_right out
  | [], out, w :: rest => by
    simp only [runsAsc]
    refine (runsAsc_perm _ _ _).trans (List.perm_iff_count.2 fun a => ?_)
    simp only [List.count_append, List.count_cons, List.count_nil]; omega
  | r :: rs, out, w :: rest => by
    simp only [runsAsc]
    split
    · refine (runsAsc_perm _ _ _).trans (List.perm_iff_count.2 fun a => ?_)
      simp only [List.count_append, List.count_cons]; omega
    · refine (runsAsc_perm _ _ _).trans (List.perm_iff_count.2 fun a => ?_)
      simp only [List.count_append, List.count_cons, List.count_reverse, List.count_nil]; omega

theorem strictAsc_pairwise : ∀ (l : List Write), strictAsc l = true →
    l.Pairwise (fun a b => a.pos < b.pos)
  | [], _ => List.Pairwise.nil
  | [a], _ => List.pairwise_singleton _ a
  | a :: b :: rest, h => by
    simp only [strictAsc, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := strictAsc_pairwise (b :: rest) h.2
    refine List.Pairwise.cons (fun x hx => ?_) ih
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact Nat.lt_trans h.1 (List.rel_of_pairwise_cons ih hx)

/-- A strictly sorted list is the only list sorted by position that is a
permutation of it. -/
theorem eq_of_perm_sorted : ∀ (A B : List Write), A ~ B → A.Pairwise (fun a b => a.pos < b.pos) →
    B.Pairwise (fun a b => decide (a.pos ≤ b.pos) = true) → A = B
  | [], B, hp, _, _ => (hp.symm.eq_nil).symm
  | a :: as, [], hp, _, _ => absurd hp.length_eq (by simp)
  | a :: as, b :: bs, hp, hA, hB => by
    by_cases hab : a = b
    · subst hab
      rw [eq_of_perm_sorted as bs (List.Perm.cons_inv hp) (List.pairwise_cons.1 hA).2
        (List.pairwise_cons.1 hB).2]
    · exfalso
      have hb : b ∈ as := by
        have := hp.symm.mem_iff.1 (List.mem_cons_self ..)
        rcases List.mem_cons.1 this with h | h
        · exact absurd h.symm hab
        · exact h
      have ha : a ∈ bs := by
        have := hp.mem_iff.1 (List.mem_cons_self ..)
        rcases List.mem_cons.1 this with h | h
        · exact absurd h hab
        · exact h
      have h1 := List.rel_of_pairwise_cons hA hb
      have h2 := List.rel_of_pairwise_cons hB ha
      simp only [decide_eq_true_eq] at h2
      omega

theorem mergeWrites_sorted : ∀ (acc l : List Write), l.Pairwise (fun a b => a.pos < b.pos) →
    (∀ w ∈ acc.head?, ∀ b ∈ l.head?, w.pos < b.pos) → mergeWrites acc l = some (acc.reverse ++ l)
  | acc, [], _, _ => by simp [mergeWrites]
  | [], b :: rest, hl, _ => by
    rw [mergeWrites, mergeWrites_sorted [b] rest (List.pairwise_cons.1 hl).2 (by
      intro w hw x hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw
      subst hw
      exact (List.pairwise_cons.1 hl).1 x (List.mem_of_mem_head? hx))]
    simp
  | w :: acc, b :: rest, hl, hh => by
    have hwb : w.pos < b.pos := hh w (by simp) b (by simp)
    rw [mergeWrites]
    simp only [Nat.ne_of_lt hwb, ↓reduceIte]
    rw [mergeWrites_sorted (b :: w :: acc) rest
      (List.pairwise_cons.1 hl).2 (by
        intro w' hw x hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw
        subst hw
        exact (List.pairwise_cons.1 hl).1 x (List.mem_of_mem_head? hx))]
    simp

theorem contents_of_strictAsc (ws : List Write) (h : strictAsc (runsAsc [] [] ws) = true) :
    contents ws = some (nzCells (runsAsc [] [] ws)) := by
  have hA := strictAsc_pairwise _ h
  have hperm : runsAsc [] [] ws ~ ws.mergeSort (fun a b => decide (a.pos ≤ b.pos)) := by
    have := runsAsc_perm [] [] ws
    simp only [List.nil_append] at this
    exact this.trans (List.mergeSort_perm ws _).symm
  have hsorted := List.pairwise_mergeSort (le := fun a b : Write => decide (a.pos ≤ b.pos))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) ws
  have heq := eq_of_perm_sorted _ _ hperm hA hsorted
  rw [contents_def, contentsFast]
  rw [← heq, mergeWrites_sorted [] _ hA (by simp)]
  simp [nzCells]

theorem nzCells_dropZ : ∀ (l : List Write), nzCells (dropZ l) = nzCells l
  | [] => rfl
  | a :: as => by
    by_cases h : a.cell = .byte 0
    · simp only [dropZ, h, ↓reduceIte, nzCells_dropZ as]
      simp [nzCells, h]
    · simp [dropZ, h]

theorem dropZ_cons_ne : ∀ (l : List Write) (b : Write) (bs : List Write), dropZ l = b :: bs →
    b.cell ≠ .byte 0
  | [], _, _, h => by simp [dropZ] at h
  | a :: as, b, bs, h => by
    by_cases ha : a.cell = .byte 0
    · simp only [dropZ, ha, ↓reduceIte] at h
      exact dropZ_cons_ne as b bs h
    · simp only [dropZ, ha, ↓reduceIte, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ha

theorem eqNZ_sound : ∀ (as bs : List Write), eqNZ as bs = true → nzCells as = nzCells bs
  | [], bs, h => by
    simp only [eqNZ, List.isEmpty_iff] at h
    rw [← nzCells_dropZ bs, h]
  | a :: as, bs, h => by
    by_cases ha : a.cell = .byte 0
    · simp only [eqNZ, ha, ↓reduceIte] at h
      rw [← eqNZ_sound as bs h]
      simp [nzCells, ha]
    · simp only [eqNZ, ha, ↓reduceIte] at h
      split at h
      · next b bs' hb =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hp, hc⟩, h⟩ := h
        have hb0 := dropZ_cons_ne bs b bs' hb
        rw [← nzCells_dropZ bs, hb]
        have := eqNZ_sound as bs' h
        simp only [nzCells, List.filter_cons, hb0, ne_eq, not_false_eq_true, decide_true,
          ↓reduceIte, List.map_cons, hp, hc] at this ⊢
        rw [this]
      · simp at h

/-! ## Static initialisers over arrays in place -/

theorem ite_pos' {α} {c : Prop} [Decidable c] (h : c) {a b : α} : (if c then a else b) = a := by
  simp [h]
theorem ite_neg' {α} {c : Prop} [Decidable c] (h : ¬c) {a b : α} : (if c then a else b) = b := by
  simp [h]
theorem dite_pos' {α} {c : Prop} [Decidable c] (h : c) {a : c → α} {b : ¬c → α} :
    dite c a b = a h := by simp [h]
theorem dite_neg' {α} {c : Prop} [Decidable c] (h : ¬c) {a : c → α} {b : ¬c → α} :
    dite c a b = b h := by simp [h]

theorem typedWrites_array (t : Target) (p : Program) (T : CType) (pos : Nat) (xs : Array StaticInit) :
    typedWrites t p T pos (.array xs) =
      match T.nonAtomic with
      | .array el (.fixed n) =>
        if xs.size = n then
          match sizeOfTy t p el.ty with
          | some sz => arrayWrites t p el.ty sz pos [] xs.toList
          | none => none
        else none
      | _ => none := by
  cases xs; simp only [typedWrites] <;> (repeat' split) <;> simp_all

theorem typedWrites_struct (t : Target) (p : Program) (T : CType) (pos : Nat) (xs : Array StaticInit) :
    typedWrites t p T pos (.struct xs) =
      match T.nonAtomic with
      | .composite c =>
        match p.composites[c]? with
        | some C =>
          if !C.isUnion && C.complete && xs.size = C.members.size then
            structWrites t p pos [] C.members.toList xs.toList
          else none
        | none => none
      | _ => none := by
  cases xs; simp only [typedWrites] <;> (repeat' split) <;> simp_all

theorem drop_toList_lt {α} (xs : Array α) {i : Nat} (h : i < xs.size) :
    xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]; simp

theorem drop_toList_ge {α} (xs : Array α) {i : Nat} (h : ¬ i < xs.size) : xs.toList.drop i = [] := by
  simp; omega

set_option linter.unusedSimpArgs false in
theorem typedWritesA_eq (t : Target) (p : Program) :
    (∀ T pos x, typedWritesA t p (weakUndefined p) T pos x = typedWrites t p T pos x) ∧
    (∀ base ms xs i acc, structWritesA t p (weakUndefined p) base ms xs i acc =
      structWrites t p base acc (ms.toList.drop i) (xs.toList.drop i)) ∧
    (∀ el sz xs i pos acc, arrayWritesA t p (weakUndefined p) el sz xs i pos acc =
      arrayWrites t p el sz pos acc (xs.toList.drop i)) := by
  apply typedWritesA.mutual_induct t p (weakUndefined p)
      (fun T pos x => typedWritesA t p (weakUndefined p) T pos x = typedWrites t p T pos x)
      (fun base ms xs i acc => structWritesA t p (weakUndefined p) base ms xs i acc =
        structWrites t p base acc (ms.toList.drop i) (xs.toList.drop i))
      (fun el sz xs i pos acc => arrayWritesA t p (weakUndefined p) el sz xs i pos acc =
        arrayWrites t p el sz pos acc (xs.toList.drop i))
  all_goals intros
  all_goals first
    | (rw [typedWritesA]; simp_all [typedWrites_array, typedWrites_struct, typedWrites, scalarWritesW_weakUndefined, bitFieldInitW_weakUndefined]; done)
    | (rw [typedWritesA, typedWrites_struct]; simp_all [scalarWritesW_weakUndefined, bitFieldInitW_weakUndefined]; done)
    | (rw [typedWritesA, typedWrites]; simp_all [scalarWritesW_weakUndefined, bitFieldInitW_weakUndefined]; done)
    | (rename_i T _ _ hT; rw [typedWritesA]; cases T <;>
        (try rename_i q l; try cases l) <;> simp_all [typedWrites_array, typedWrites_struct, typedWrites, scalarWritesW_weakUndefined, bitFieldInitW_weakUndefined]; done)
    | skip
  case case12 hT _ hC h =>
    rw [typedWritesA, typedWrites_struct]; simp only [hT, hC]; rw [ite_neg' h, ite_neg' h]
  case case18 hT _ hC h =>
    rw [typedWritesA, typedWrites]; simp only [hT, hC]; rw [ite_neg' h, ite_neg' h]
  case case21 base ms xs i acc h m hm w ws hw ih2 ih1 =>
    obtain ⟨hi, hm'⟩ := Array.getElem?_eq_some_iff.1 hm
    rw [structWritesA, dite_pos' h, drop_toList_lt xs h, drop_toList_lt ms hi, hm']
    simp only [hm, structWrites]
    subst w
    cases hb : m.bitField <;> simp_all [bitFieldInitW_weakUndefined]
  case case22 base ms xs i acc h m hm w hw ih1 =>
    obtain ⟨hi, hm'⟩ := Array.getElem?_eq_some_iff.1 hm
    rw [structWritesA, dite_pos' h, drop_toList_lt xs h, drop_toList_lt ms hi, hm']
    simp only [hm, structWrites]
    subst w
    cases hb : m.bitField <;> simp_all [bitFieldInitW_weakUndefined]
  case case23 base ms xs i acc h hm =>
    rw [structWritesA, dite_pos' h, drop_toList_lt xs h, hm, drop_toList_ge ms (by simpa using hm)]
    simp [structWrites]
  case case24 base ms xs i acc h hi =>
    rw [structWritesA, dite_neg' h, ite_pos' hi, drop_toList_ge xs h, drop_toList_lt ms hi]
    simp [structWrites]
  case case25 base ms xs i acc h hi =>
    rw [structWritesA, dite_neg' h, ite_neg' hi, drop_toList_ge xs h, drop_toList_ge ms hi]
    simp [structWrites]
  case case26 el sz xs i pos acc h ws hw ih2 ih1 =>
    rw [arrayWritesA, dite_pos' h, hw, drop_toList_lt xs h, arrayWrites, ← ih2, hw]
    exact ih1
  case case27 el sz xs i pos acc h hw ih1 =>
    rw [arrayWritesA, dite_pos' h, hw, drop_toList_lt xs h, arrayWrites, ← ih1, hw]
  case case28 el sz xs i pos acc h =>
    rw [arrayWritesA, dite_neg' h, drop_toList_ge xs h, arrayWrites]

theorem typedContentsW_eq (t : Target) (p : Program) :
    typedContentsW t p (weakUndefined p) = typedContents t p := by
  funext T x
  rw [typedContentsW, typedContents, (typedWritesA_eq t p).1]
  rfl

theorem wholeOK_sound {t : Target} {p : Program} {T : QualType} {gi : GlobalInit}
    (h4 : wholeOK t p (weakUndefined p) T gi = true) :
    (typedContents t p T.ty gi.typed).isSome ∧
      typedContents t p T.ty gi.typed = flatContents gi.flat.toList := by
  unfold wholeOK at h4
  split at h4
  · next n hn =>
    split at h4
    · next A hA =>
      obtain ⟨ws, hws, rfl⟩ := Option.map_eq_some_iff.1 hA
      dsimp only at h4
      split at h4
      · next hs =>
        have hs' : (runsAsc [] [] ws).all (·.pos < n) = true ∧ strictAsc (runsAsc [] [] ws) = true ∧
            strictAsc (runsAsc [] [] (flatWrites 0 [] gi.flat.toList)) = true := by
          simpa [Bool.and_eq_true, and_assoc] using hs
        have hall : ws.all (·.pos < n) = true := by
          have hp := runsAsc_perm [] [] ws
          have h0 := hs'.1
          rw [List.all_eq_true] at h0 ⊢
          intro x hx
          exact h0 x (hp.mem_iff.2 (by simpa using hx))
        have hT : typedContents t p T.ty gi.typed = contents ws := by
          unfold typedContents; rw [← (typedWritesA_eq t p).1, hws, hn]; simp [hall]
        rw [hT, flatContents, contents_of_strictAsc _ hs'.2.1, contents_of_strictAsc _ hs'.2.2,
          eqNZ_sound _ _ h4]
        simp
      · unfold initContentsSlow at h4
        rw [typedContentsW_eq] at h4
        split at h4
        · next c hc =>
          simp only [decide_eq_true_eq] at h4
          rw [hc, ← h4]
          simp
        · simp at h4
    · simp at h4
  · simp at h4

theorem contents_of_perm_sorted (G ws : List Write) (hp : G ~ ws)
    (hG : G.Pairwise (fun a b => a.pos < b.pos)) : contents ws = some (nzCells G) := by
  have hperm : G ~ ws.mergeSort (fun a b => decide (a.pos ≤ b.pos)) :=
    hp.trans (List.mergeSort_perm ws _).symm
  have hsorted := List.pairwise_mergeSort (le := fun a b : Write => decide (a.pos ≤ b.pos))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) ws
  have heq := eq_of_perm_sorted _ _ hperm hG hsorted
  rw [contents_def, contentsFast]
  rw [← heq, mergeWrites_sorted [] _ hG (by simp)]
  simp [nzCells]

theorem bytesAt_acc : ∀ (pos : Nat) (bs : List Nat) (acc : List Write),
    bytesAt pos bs acc = bytesAt pos bs [] ++ acc
  | pos, [], acc => by simp [bytesAt]
  | pos, b :: bs, acc => by
    rw [bytesAt, bytesAt, bytesAt_acc (pos + 1) bs, bytesAt_acc (pos + 1) bs [_]]
    simp

theorem itemWrites_acc (pos : Nat) (acc : List Write) (it : DataItem) :
    itemWrites pos acc it = itemWrites pos [] it ++ acc := by
  cases it <;> simp [itemWrites, bytesAt_acc _ _ acc]

theorem flatWrites_acc : ∀ (pos : Nat) (acc : List Write) (F : List DataItem),
    flatWrites pos acc F = flatWrites pos [] F ++ acc
  | pos, acc, [] => by simp [flatWrites]
  | pos, acc, it :: F => by
    rw [flatWrites, flatWrites, flatWrites_acc _ (itemWrites pos acc it),
      flatWrites_acc _ (itemWrites pos [] it), itemWrites_acc pos acc]
    simp

theorem takeChunk_spec : ∀ (n : Nat) (L c rest : List DataItem), takeChunk n L = some (c, rest) →
    ∀ pos acc, flatWrites pos acc L = flatWrites (pos + n) (flatWrites pos acc c) rest
  | 0, L, c, rest, h, pos, acc => by
    simp only [takeChunk, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [flatWrites]
  | _ + 1, [], c, rest, h, _, _ => by simp [takeChunk] at h
  | n + 1, it :: L, c, rest, h, pos, acc => by
    cases it with
    | zeros k =>
      simp only [takeChunk] at h
      split at h
      · next hk =>
        obtain ⟨⟨c', r'⟩, hc, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        rw [flatWrites, takeChunk_spec _ L c' r' hc]
        simp only [itemSize, itemWrites, flatWrites]
        congr 1; omega
      · next hk =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [flatWrites, itemSize, itemWrites]
        congr 1; omega
    | _ =>
      simp only [takeChunk] at h
      split at h
      · next hs =>
        obtain ⟨⟨c', r'⟩, hc, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        rw [flatWrites, takeChunk_spec _ L c' r' hc, flatWrites]
        congr 1; simp only [itemSize] at hs ⊢; omega
      · simp at h

theorem flatWrites_zerosPre (z : Nat) (F : List DataItem) (pos : Nat) (acc : List Write) :
    flatWrites pos acc (zerosPre z F) = flatWrites (pos + z) acc F := by
  unfold zerosPre
  split
  · next h => subst h; simp
  · simp [flatWrites, itemSize, itemWrites]

theorem flatWrites_leadZeros (F : List DataItem) (pos : Nat) (acc : List Write) :
    flatWrites pos acc F = flatWrites (pos + (leadZeros F).1) acc (leadZeros F).2 := by
  unfold leadZeros
  split
  · simp [flatWrites, itemSize, itemWrites]
  · simp

theorem inRangeB_sound {lo n : Nat} {A : List Write} (h : inRangeB lo n A = true) :
    ∀ w ∈ A, lo ≤ w.pos ∧ w.pos < lo + n := by
  intro w hw
  have := List.all_eq_true.1 h w hw
  simpa using this

theorem nzCells_append (A B : List Write) : nzCells (A ++ B) = nzCells A ++ nzCells B := by
  simp [nzCells]

theorem typedWritesA_zero (t : Target) (p : Program) (T : CType) (pos : Nat) :
    typedWritesA t p (weakUndefined p) T pos .zero = some [] := by rw [typedWritesA]

theorem isZeroInit_eq {x : StaticInit} (h : isZeroInit x = true) : x = .zero := by
  cases x <;> simp_all [isZeroInit]

/-- The invariant of `chunksAgree`: the remaining elements' writes (`Wr`)
and the remaining items' writes (`Hr`), rearranged into strictly ascending
lists `G` and `H` above the current element, with the same nonzero cells. -/
theorem chunksAgree_sound (t : Target) (p : Program) (el : CType) (sz : Nat) (xs : Array StaticInit) :
    ∀ (i z : Nat) (F : List DataItem), chunksAgree t p (weakUndefined p) el sz xs i z F = true →
    ∃ Wr Hr G H : List Write,
      (∀ acc, arrayWrites t p el sz (i * sz) acc (xs.toList.drop i) = some (Wr ++ acc)) ∧
      (∀ acc, flatWrites (i * sz + z) acc F = Hr ++ acc) ∧
      G ~ Wr ∧ H ~ Hr ∧ G.Pairwise (fun a b => a.pos < b.pos) ∧ H.Pairwise (fun a b => a.pos < b.pos) ∧
      (∀ w ∈ G, i * sz ≤ w.pos ∧ w.pos < xs.size * sz) ∧ (∀ w ∈ H, i * sz ≤ w.pos) ∧
      nzCells G = nzCells H
  | i, z, F, h => by
    rw [chunksAgree] at h
    split at h
    · next hi =>
      split at h
      · next hz =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
        obtain ⟨Wr, Hr, G, H, hW, hH, hG, hH', hGs, hHs, hGb, hHb, hn⟩ :=
          chunksAgree_sound t p el sz xs (i + 1) (z - sz) F h
        refine ⟨Wr, Hr, G, H, fun acc => ?_, fun acc => ?_, hG, hH', hGs, hHs, fun w hw => ?_,
          fun w hw => ?_, hn⟩
        · rw [drop_toList_lt xs hi, arrayWrites, isZeroInit_eq hz.2, ← (typedWritesA_eq t p).1,
            typedWritesA_zero]
          simp only [List.nil_append]
          rw [← Nat.succ_mul, hW]
        · rw [← hH acc]; congr 1; rw [Nat.succ_mul]; omega
        · have h1 := hGb w hw
          have : i * sz ≤ (i + 1) * sz := Nat.mul_le_mul_right _ (Nat.le_succ i)
          exact ⟨by omega, h1.2⟩
        · have := hHb w hw
          have : i * sz ≤ (i + 1) * sz := Nat.mul_le_mul_right _ (Nat.le_succ i)
          omega
      · split at h
        · next c rest hc =>
          split at h
          · next w hw =>
            simp only [Bool.and_eq_true] at h
            obtain ⟨⟨⟨⟨⟨hrA, hrB⟩, hsA⟩, hsB⟩, heq⟩, h⟩ := h
            obtain ⟨Wr, Hr, G, H, hW, hH, hG, hH', hGs, hHs, hGb, hHb, hn⟩ :=
              chunksAgree_sound t p el sz xs (i + 1) _ _ h
            have hA := inRangeB_sound hrA
            have hB := inRangeB_sound hrB
            refine ⟨Wr ++ w, Hr ++ flatWrites (i * sz) [] c, runsAsc [] [] w ++ G,
              runsAsc [] [] (flatWrites (i * sz) [] c) ++ H, fun acc => ?_, fun acc => ?_, ?_, ?_, ?_, ?_,
              fun x hx => ?_, fun x hx => ?_, ?_⟩
            · rw [drop_toList_lt xs hi, arrayWrites, ← (typedWritesA_eq t p).1, hw]
              simp only
              rw [← Nat.succ_mul, hW]
              simp
            · rw [← flatWrites_zerosPre, takeChunk_spec _ _ _ _ hc, flatWrites_leadZeros rest,
                show i * sz + sz + (leadZeros rest).1 = (i + 1) * sz + (leadZeros rest).1 by
                  rw [Nat.succ_mul], hH, flatWrites_acc _ acc c]
              simp
            · refine ((runsAsc_perm [] [] w).append hG).trans ?_
              simpa using List.perm_append_comm
            · refine ((runsAsc_perm [] [] _).append hH').trans ?_
              simpa using List.perm_append_comm
            · refine List.pairwise_append.2 ⟨strictAsc_pairwise _ hsA, hGs, fun a ha b hb => ?_⟩
              have := hA a ha; have := (hGb b hb).1; rw [Nat.succ_mul] at this; omega
            · refine List.pairwise_append.2 ⟨strictAsc_pairwise _ hsB, hHs, fun a ha b hb => ?_⟩
              have := hB a ha; have := hHb b hb; rw [Nat.succ_mul] at this; omega
            · rcases List.mem_append.1 hx with hx | hx
              · have := hA x hx
                have : (i + 1) * sz ≤ xs.size * sz := Nat.mul_le_mul_right _ hi
                rw [Nat.succ_mul] at this; omega
              · have := hGb x hx
                have : i * sz ≤ (i + 1) * sz := Nat.mul_le_mul_right _ (Nat.le_succ i)
                omega
            · rcases List.mem_append.1 hx with hx | hx
              · exact (hB x hx).1
              · have := hHb x hx
                have : i * sz ≤ (i + 1) * sz := Nat.mul_le_mul_right _ (Nat.le_succ i)
                omega
            · rw [nzCells_append, nzCells_append, eqNZ_sound _ _ heq, hn]
          · simp at h
        · simp at h
    · next hi =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨[], [], [], [], fun acc => ?_, fun acc => by simp [flatWrites], by simp, by simp, by simp,
        by simp, by simp, by simp, rfl⟩
      rw [drop_toList_ge xs hi]
      simp [arrayWrites]
termination_by i => xs.size - i

theorem chunkedOK_sound {t : Target} {p : Program} {T : QualType} {gi : GlobalInit}
    (h : chunkedOK t p (weakUndefined p) T gi = true) :
    (typedContents t p T.ty gi.typed).isSome ∧
      typedContents t p T.ty gi.typed = flatContents gi.flat.toList := by
  unfold chunkedOK at h
  split at h
  · next el n xs hT hx =>
    split at h
    · next sz hsz =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hn, h⟩ := h
      obtain ⟨Wr, Hr, G, H, hW, hH, hG, hH', hGs, hHs, hGb, -, hnz⟩ :=
        chunksAgree_sound t p el.ty sz xs 0 0 _ h
      have hW0 := hW []
      have hH0 := hH []
      simp only [Nat.zero_mul, List.drop_zero, List.append_nil, Nat.add_zero] at hW0 hH0
      have hall : Wr.all (·.pos < n * sz) = true := by
        rw [List.all_eq_true]
        intro x hx
        have := (hGb x (hG.mem_iff.2 hx)).2
        rw [hn] at this
        simpa using this
      have hs : sizeOfTy t p T.ty = some (n * sz) := by
        rw [hT]; cases el; simp only [QualType.ty] at hsz; simp [sizeOfTy, hsz]
      have hT' : typedContents t p T.ty gi.typed = contents Wr := by
        unfold typedContents
        rw [hs, hT, hx, typedWrites_array]
        simp only [CType.nonAtomic, hn, ↓reduceIte, hsz, hW0]
        exact ite_pos' hall
      rw [hT', flatContents, hH0, contents_of_perm_sorted G Wr hG hGs,
        contents_of_perm_sorted H Hr hH' hHs, hnz]
      simp
    · simp at h
  · simp at h

theorem initAgreesB_sound {t : Target} {p : Program} {T : QualType} {gi : GlobalInit}
    (h : initAgreesB t p (weakUndefined p) T gi = true) : InitAgrees t p T gi := by
  unfold initAgreesB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  rcases h4 with h4 | h4
  · exact chunkedOK_sound h4
  · exact wholeOK_sound h4

theorem contentsEqB_sound {W : List Write} {F : List DataItem} (h : contentsEqB W F = true) :
    (contents W).isSome ∧ contents W = flatContents F := by
  unfold contentsEqB at h
  dsimp only at h
  by_cases hs : (strictAsc (runsAsc [] [] W) && strictAsc (runsAsc [] [] (flatWrites 0 [] F))) = true
  · rw [if_pos hs] at h
    simp only [Bool.and_eq_true] at hs
    rw [flatContents, contents_of_strictAsc _ hs.1, contents_of_strictAsc _ hs.2, eqNZ_sound _ _ h]
    simp
  · rw [if_neg hs] at h
    split at h
    · next c hc =>
      simp only [decide_eq_true_eq] at h
      rw [hc, ← h]
      simp
    · simp at h

theorem flexInitAgreesB_sound {t : Target} {p : Program} {T : QualType} {gi : GlobalInit}
    (h : flexInitAgreesB t p (weakUndefined p) T gi = true) : FlexInitAgrees t p T gi := by
  unfold flexInitAgreesB at h
  unfold FlexInitAgrees
  split at h
  · next off e inits h1 h2 =>
    rw [h1, h2]
    simp only
    split at h
    · next last rest h3 =>
      rw [h3]
      simp only [Bool.and_eq_true] at h
      obtain ⟨hl, h⟩ := h
      refine ⟨?_, ?_⟩
      · split at hl <;> simp_all
      · rw [← (typedWritesA_eq t p).1, ← (typedWritesA_eq t p).1]
        split at h
        · next n es ws fs hn hes hws hfs =>
          rw [hn, hes, hws, hfs]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩ := h
          exact ⟨ha, hb, hc, hd, he, contentsEqB_sound hf⟩
        · simp at h
    · simp at h
  · simp at h

theorem globalInitAgreesB_sound {t : Target} {p : Program} {T : QualType} {gi : GlobalInit}
    (h : globalInitAgreesB t p (weakUndefined p) T gi = true) : GlobalInitAgrees t p T gi := by
  unfold globalInitAgreesB at h
  unfold GlobalInitAgrees
  by_cases h0 : gi.flexCount = 0
  · simp only [h0, ↓reduceIte] at h ⊢
    exact initAgreesB_sound h
  · simp only [h0, ↓reduceIte] at h ⊢
    exact flexInitAgreesB_sound h

theorem scalarExprs_array (acc : List Expr) (xs : Array StaticInit) :
    scalarExprs acc (.array xs) = scalarExprsList acc xs.toList := by cases xs; rfl

theorem scalarExprs_struct (acc : List Expr) (xs : Array StaticInit) :
    scalarExprs acc (.struct xs) = scalarExprsList acc xs.toList := by cases xs; rfl

theorem checkInit_sound (C : Ctx) :
    (∀ x, checkInit C x = .ok () → ∀ acc e, e ∈ scalarExprs acc x → e ∈ acc ∨ checkExpr C e = .ok ()) ∧
    (∀ xs i, checkInits C xs i = .ok () → ∀ acc e, e ∈ scalarExprsList acc (xs.toList.drop i) →
      e ∈ acc ∨ checkExpr C e = .ok ()) := by
  apply checkInit.mutual_induct
    (fun x => checkInit C x = .ok () → ∀ acc e, e ∈ scalarExprs acc x → e ∈ acc ∨ checkExpr C e = .ok ())
    (fun xs i => checkInits C xs i = .ok () → ∀ acc e, e ∈ scalarExprsList acc (xs.toList.drop i) →
      e ∈ acc ∨ checkExpr C e = .ok ())
  · intro e h acc e' he
    rw [checkInit] at h
    simp only [scalarExprs, List.mem_cons] at he
    rcases he with rfl | he
    · exact .inr h
    · exact .inl he
  · intro xs ih h acc e he
    rw [checkInit] at h
    rw [scalarExprs_array] at he
    exact ih h acc e (by simpa using he)
  · intro xs ih h acc e he
    rw [checkInit] at h
    rw [scalarExprs_struct] at he
    exact ih h acc e (by simpa using he)
  · intro i x ih h acc e he
    rw [checkInit] at h
    exact ih h acc e he
  · intro x h1 h2 h3 h4 _ acc e he
    cases x <;> first
      | exact .inl (by simpa [scalarExprs] using he)
      | exact absurd rfl (h1 _) | exact absurd rfl (h2 _) | exact absurd rfl (h3 _)
      | exact absurd rfl (h4 _ _)
  · intro xs i hi ih1 ih2 h acc e he
    rw [checkInits, dite_pos' hi] at h
    simp only [bind_ok] at h
    rw [drop_toList_lt xs hi, scalarExprsList] at he
    rcases ih2 h.2 _ e he with he | he
    · exact ih1 h.1 acc e he
    · exact .inr he
  · intro xs i hi _ acc e he
    rw [drop_toList_ge xs hi, scalarExprsList] at he
    exact .inl he
theorem allScalars_sound (f : Expr → Bool) :
    (∀ x, allScalars f x = true → ∀ acc e, e ∈ scalarExprs acc x → e ∈ acc ∨ f e = true) ∧
    (∀ xs i, allScalarsA f xs i = true → ∀ acc e, e ∈ scalarExprsList acc (xs.toList.drop i) →
      e ∈ acc ∨ f e = true) := by
  apply allScalars.mutual_induct
    (fun x => allScalars f x = true → ∀ acc e, e ∈ scalarExprs acc x → e ∈ acc ∨ f e = true)
    (fun xs i => allScalarsA f xs i = true → ∀ acc e, e ∈ scalarExprsList acc (xs.toList.drop i) →
      e ∈ acc ∨ f e = true)
  · intro e h acc e' he
    rw [allScalars] at h
    simp only [scalarExprs, List.mem_cons] at he
    rcases he with rfl | he
    · exact .inr h
    · exact .inl he
  · intro xs ih h acc e he
    rw [allScalars] at h
    rw [scalarExprs_array] at he
    exact ih h acc e (by simpa using he)
  · intro xs ih h acc e he
    rw [allScalars] at h
    rw [scalarExprs_struct] at he
    exact ih h acc e (by simpa using he)
  · intro i x ih h acc e he
    rw [allScalars] at h
    exact ih h acc e he
  · intro x h1 h2 h3 h4 _ acc e he
    cases x <;> first
      | exact .inl (by simpa [scalarExprs] using he)
      | exact absurd rfl (h1 _) | exact absurd rfl (h2 _) | exact absurd rfl (h3 _)
      | exact absurd rfl (h4 _ _)
  · intro xs i hi ih1 ih2 h acc e he
    rw [allScalarsA, dite_pos' hi, Bool.and_eq_true] at h
    rw [drop_toList_lt xs hi, scalarExprsList] at he
    rcases ih2 h.2 _ e he with he | he
    · exact ih1 h.1 acc e he
    · exact .inr he
  · intro xs i hi _ acc e he
    rw [drop_toList_ge xs hi, scalarExprsList] at he
    exact .inl he

theorem addrOK_sound {p : Program} {it : DataItem} (h : addrOK (threadLocalSymbols p) it = true) :
    addrNotThreadLocal p it := by
  cases it <;> simp_all [addrOK, addrNotThreadLocal]

theorem weakUndefinedSymbols_contains (p : Program) (s : String) :
    (weakUndefinedSymbols p).contains s = weakUndefined p s := by
  have : weakUndefinedSymbols p = weakUndefinedList p := by
    simp [weakUndefinedSymbols, weakUndefinedList, Array.toList_map]
  rw [this, weakUndefinedList_contains]

/-- The set of the undefined weak symbols `checkWellTyped` builds asks
`weakUndefined`. -/
theorem weakSet_contains (p : Program) :
    (KSet.ofList (weakUndefinedSymbols p)).contains = weakUndefined p := by
  funext s; rw [KSet.contains_ofList, weakUndefinedSymbols_contains]

theorem checkGlobal_sound {C : Ctx} (hC : C.Valid) (hE : C.env = Env.global C.env.target C.env.prog)
    {tys : TypeMemo.Cache (tyDag C.env.target C.env.prog)} {vms : TypeMemo.Cache TypeMemo.vmDag}
    (g : GlobalVar)
    (h : checkGlobal C (threadLocalSymbols C.env.prog) (.ofList (threadLocalSymbols C.env.prog))
      (.ofList (weakUndefinedSymbols C.env.prog)) tys vms g = .ok ()) :
    GlobalWT C.env.target C.env.prog g := by
  simp only [checkGlobal, weakSet_contains, scalarAddrsOKW_eq, (checkInitW_eq _ _).1, map_const_bind,
    tyOKQ_eq, isVMTyQ_eq, bind_ok, req_ok, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h5, hc, hnc, hvm, h4⟩ := h
  refine ⟨h1, fun hs => ?_, fun hd => ?_, fun gi hgi => ?_,
    fun gi hgi => ?_, fun gi hgi => ?_, fun hs => ?_, fun hs => ?_, fun hs => ?_,
    by simpa [Bool.and_eq_true, List.isEmpty_iff, and_assoc] using hvm⟩
  · rcases h2 with h2 | h2
    · simp [h2] at hs
    · exact h2
  · rcases h3 with h3 | h3
    · exact absurd h3 hd
    · exact h3
  · rw [hgi] at h4
    simp only [bind_ok, req_ok] at h4
    refine ⟨globalInitAgreesB_sound h4.1, fun e he => hE ▸ ?_⟩
    rcases (checkInit_sound C).1 _ h4.2.1 [] e he with he | he
    · simp at he
    · exact checkExpr_sound C hC e he
  · rw [hgi] at h4
    simp only [bind_ok, req_ok, List.all_eq_true] at h4
    exact fun it hit => addrOK_sound (h4.2.2.1 it hit)
  · rw [hgi] at h4
    simp only [bind_ok, req_ok, List.all_eq_true] at h4
    have hs : ∀ l : List String, (fun s => (KSet.ofList l).contains s) = l.contains :=
      fun l => funext fun _ => KSet.contains_ofList l _
    intro e he
    rcases (allScalars_sound _).1 _ h4.2.2.2 [] e he with he | he
    · simp at he
    · simpa only [hs, show (weakUndefinedSymbols C.env.prog).contains = weakUndefined C.env.prog from
        funext (weakUndefinedSymbols_contains _)] using he
  · rcases h5 with h5 | h5
    · simp [h5] at hs
    · exact h5
  · rcases hc with hc | hc
    · simp [hc] at hs
    · simpa [Bool.and_eq_true, Option.isNone_iff_eq_none, and_assoc] using hc
  · rcases hnc with hnc | hnc
    · simp [hnc] at hs
    · simpa [Bool.and_eq_true, Option.isNone_iff_eq_none, and_assoc] using hnc

theorem checkFunction_sound {C : Ctx} (hC : C.Valid) (f : FunctionDecl)
    (h : checkFunction C f = .ok ()) : FunctionWT C.env.target C.env.prog f := by
  simp only [checkFunction, bind_ok, req_ok, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, askTy2_eq, tyOKE_eq, forInitsK_eq, bufferFormsK_eq, bodyBindersK_eq, checkStmtK_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun hs => ?_, fun b hb => ?_⟩
  · rcases h2 with h2 | h2
    · simp [h2] at hs
    · exact h2
  · rw [hb] at h3
    simp only [bind_ok, req_ok, List.all_eq_true, Bool.and_eq_true,
      Bool.or_eq_true] at h3
    obtain ⟨hn, hv, hr, hp, hbl, hfi, hbf, hb1, hb2, h3⟩ := h3
    split at h3
    next sc ls hsc hls =>
      obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 hn
      obtain ⟨hn', -, -⟩ := insertFresh_spec _ _ _ hs'
      obtain ⟨-, -, hsc'⟩ := insertFresh_spec _ _ _ hsc
      obtain ⟨hln, -, hls'⟩ := insertFresh_spec _ _ _ hls
      have hV : Ctx.Valid
          { env := Env.ofFunction C.env.target C.env.prog f b, syms := C.syms, shared := C.shared, consts := C.consts,
            vars := buildVars (Env.ofFunction C.env.target C.env.prog f b).vars, scope := sc,
            labels := ls, labelLive := (Env.ofFunction C.env.target C.env.prog f b).labels.foldl
              (fun m (x : String × Live) => m.insert x.1 x.2) {}, fnName := f.name,
            tys := localTypes (askTy2 C.env.target C.env.prog (TypeMemo.Cache.empty _) C.gtys
              (.function f.type)).1.2 (Env.ofFunction C.env.target C.env.prog f b).vars,
            vms := localVMTypes (Env.ofFunction C.env.target C.env.prog f b).vars,
            gtys := C.gtys, gvms := C.gvms } :=
        ⟨hC.syms, hC.shared, fun n v hv => buildVars_ok _ n v hv, fun x => by simpa using hsc' x,
          fun x => by simp [Env.ofFunction], fun x => by simpa using hls' x, hln, hC.consts, fun n T hn => by
            rcases foldInsert_get (fun x : String × Live => x.1) (fun x : String × Live => x.2) _ {} n T hn with ⟨x, hx, h1, h2⟩ | hn
            · subst h1; subst h2; exact hx
            · simp at hn⟩
      obtain ⟨_, hb1'⟩ := Option.isSome_iff_exists.1 hb1
      obtain ⟨_, hb2'⟩ := Option.isSome_iff_exists.1 hb2
      exact ⟨hn', hv, hr, paramsOKB_sound _ _ _ _ _ hp, hln,
        ⟨(insertFresh_spec _ _ _ hb1').1, (insertFresh_spec _ _ _ hb2').1⟩, hbl, hfi, hbf,
        checkStmt_sound _ hV _ _ h3⟩
    · simp at h3
    · simp at h3

theorem global_valid (t : Target) (p : Program) (G : TypeMemo.Cache (tyDag t p))
    (V : TypeMemo.Cache TypeMemo.vmDag) :
    ({ env := Env.global t p, syms := buildSyms p, shared := buildShared p, consts := constTable p,
       gtys := G, gvms := V } : Ctx).Valid :=
  ⟨fun s x h => buildSyms_ok p s x h, fun n x h => buildShared_ok p n x h, fun n v h => by simp at h, fun x => by simp [Env.global],
    fun x => by simp [Env.global], fun x => by simp [Env.global], by simp [Env.global], constTable_stable p, fun n T h => by simp at h⟩

theorem compositeWFB_sound {t : Target} {p : Program} {C : Composite}
    (h : compositeWFB t p C = true) : CompositeWF t p C := by
  unfold compositeWFB at h
  rw [Bool.and_eq_true] at h
  refine ⟨fun m hm => ?_, of_decide_eq_true h.2⟩
  have := Array.all_eq_true_iff_forall_mem.1 h.1 m (by simpa using hm)
  exact of_decide_eq_true this

theorem enumWFB_sound {t : Target} {e : EnumInfo} (h : enumWFB t e = true) : EnumWF t e := by
  intro ev hm
  have := Array.all_eq_true_iff_forall_mem.1 h ev (by simpa using hm)
  simpa using this

theorem stringWFB_sound {t : Target} {s : StringData} (h : stringWFB t s = true) : StringWF t s := by
  intro u hm
  have := List.all_eq_true.1 h u hm
  simpa using this

theorem acyclicB_sound {p : Program} {rank : Nat → Nat} (h : acyclicB p rank = true) :
    CompositesAcyclic p := by
  refine ⟨rank, fun c C hC m hm d hd => ?_⟩
  have hc : c < p.composites.size := by
    rcases Nat.lt_or_ge c p.composites.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at hC
  have := List.all_eq_true.1 h c (List.mem_range.2 hc)
  rw [hC] at this
  have := List.all_eq_true.1 this m hm
  rw [hd] at this
  simpa using this

theorem vmStaticsOK_sound {p : Program} {vms : TypeMemo.Cache TypeMemo.vmDag}
    (h : vmStaticsOK p vms = true) :
    ∀ g ∈ p.globals.toList, isVMTy g.type.ty = true → (programVMStatics p).count g.symbol = 1 := by
  intro g hm hvm
  simp only [vmStaticsOK, isVMTyQ_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with h | h
  · have : p.globals.any (fun g => isVMTy g.type.ty) = true :=
      Array.any_eq_true'.2 ⟨g, by simpa using hm, hvm⟩
    simp [this] at h
  · have := Array.all_eq_true_iff_forall_mem.1 h g (by simpa using hm)
    simpa [hvm] using this

/-- `WellTyped`, from the facts about the program as a whole
(`checkProgramPre`, `checkSharedNames`, `checkProgramPost`, with any memos)
and the judgements of its objects and functions, however they were
established. -/
theorem wellTyped_of_facts {t : Target} {p : Program} {tys : TypeMemo.Cache (tyDag t p)}
    {vms : TypeMemo.Cache TypeMemo.vmDag}
    (hpre : checkProgramPre t p = .ok ()) (hnames : checkSharedNames p = .ok ())
    (hpost : checkProgramPost t p tys vms = .ok ())
    (hg : ∀ g ∈ p.globals.toList, GlobalWT t p g) (hf : ∀ f ∈ p.functions.toList, FunctionWT t p f)
    (hsg : ∀ g ∈ p.sharedGlobals.toList, GlobalWT t p g)
    (hsf : ∀ f ∈ p.sharedFunctions.toList, FunctionWT t p f) :
    WellTyped t p := by
  simp only [checkProgramPre, bind_ok, req_ok, reqL_ok, decide_eq_true_eq] at hpre
  simp only [checkSharedNames, reqL_ok] at hnames
  simp only [checkProgramPost, bind_ok, req_ok] at hpost
  obtain ⟨ht, hs, hc, hac, he, hstr⟩ := hpre
  obtain ⟨hsgo, hsfo, htd, hvs, hfa⟩ := hpost
  refine ⟨ht, ?_, fun C hm => ?_, acyclicB_sound hac, fun e hm => ?_, fun s hm => ?_, hg, hf,
    ?_, hsg, hsf, fun g hm => ?_, fun f hm => ?_, fun td hm => ?_,
    vmStaticsOK_sound hvs, fun a hm => ?_⟩
  · obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 hs
    exact (insertFresh_spec _ _ _ hs').1
  · exact compositeWFB_sound (by simpa using forAllL_ok hc C hm)
  · exact enumWFB_sound (by simpa using forAllL_ok he e hm)
  · exact stringWFB_sound (by simpa using forAllL_ok hstr s hm)
  · obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 hnames
    exact (insertFresh_spec _ _ _ hs').1
  · simpa using forAllL_ok hsgo g hm
  · simpa using forAllL_ok hsfo f hm
  · simpa [tyOKQ_eq] using forAllL_ok htd td hm
  · simpa using forAllL_ok hfa a hm

/-- The validity of the context of the program's objects and functions. -/
theorem programCtx_valid (t : Target) (p : Program) (tys : TypeMemo.Cache (tyDag t p))
    (vms : TypeMemo.Cache TypeMemo.vmDag) : (programCtx t p tys vms).Valid :=
  global_valid t p tys vms

/-- **Soundness of the checker.** -/
theorem checkWellTyped_sound {t : Target} {p : Program} (h : checkWellTyped t p = .ok ()) :
    WellTyped t p := by
  simp only [checkWellTyped, bind_ok] at h
  obtain ⟨hpre, hg, hf, hn, hsg, hsf, hpost⟩ := h
  have hV := programCtx_valid t p (globalTypes t p) (nonVMTypes p)
  exact wellTyped_of_facts hpre hn hpost
    (fun g hm => checkGlobal_sound hV rfl g (forAllL_ok hg g hm))
    (fun f hm => checkFunction_sound hV f (forAllL_ok hf f hm))
    (fun g hm => checkGlobal_sound hV rfl g (forAllL_ok hsg g hm))
    (fun f hm => checkFunction_sound hV f (forAllL_ok hsf f hm))

/-- `checkWellTyped_sound`, from the Boolean result: the form for
`decide +kernel`, which reduces the checker on a frozen program (issue
#253; docs/INTERFACE.md, *Embedding C in Lean*):

    theorem ok : WellTyped .x86_64_linux lit.elaborated.program :=
      wellTyped_of_isOk (by decide +kernel)
-/
theorem wellTyped_of_isOk {t : Target} {p : Program} (h : (checkWellTyped t p).isOk = true) :
    WellTyped t p :=
  checkWellTyped_sound (by
    cases e : checkWellTyped t p with
    | ok u => rfl
    | error _ => simp [e, Except.isOk, Except.toBool] at h)

end LeanCFrontend.Check
