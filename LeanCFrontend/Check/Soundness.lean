/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Check.Checker
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas
import Std.Data.TreeSet.Lemmas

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

/-! ## The `Except` plumbing -/

@[simp] theorem bind_ok {ε} (x y : Except ε Unit) :
    (do x; y) = (Except.ok () : Except ε Unit) ↔ x = .ok () ∧ y = .ok () := by
  cases x <;> simp [bind, Except.bind]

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

theorem insertFresh_spec : ∀ (s : Std.HashSet String) (l : List String) (s' : Std.HashSet String),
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
        simp [Std.HashSet.contains_insert] at this
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · simpa using hx
        · have := h2 y hy
          simp only [Std.HashSet.contains_insert, Bool.or_eq_false_iff] at this
          exact this.2
      · intro y
        rw [h3]
        simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
        constructor
        · rintro (h | rfl | h) <;> simp_all
        · rintro ((rfl | h) | h) <;> simp_all

theorem insertFreshT_spec : ∀ (s : Std.TreeSet String compare) (l : List String)
    (s' : Std.TreeSet String compare), insertFreshT s l = some s' →
    l.Nodup ∧ (∀ x ∈ l, s.contains x = false) ∧ ∀ y, s'.contains y = true ↔ (y ∈ l ∨ s.contains y = true)
  | s, [], s', h => by
    simp only [insertFreshT, Option.some.injEq] at h
    subst h; simp
  | s, x :: xs, s', h => by
    simp only [insertFreshT] at h
    split at h
    · simp at h
    next hx =>
      obtain ⟨h1, h2, h3⟩ := insertFreshT_spec _ xs s' h
      refine ⟨List.nodup_cons.2 ⟨?_, h1⟩, ?_, ?_⟩
      · intro hm
        have := h2 x hm
        simp [Std.TreeSet.contains_insert] at this
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact Bool.eq_false_iff.2 hx
        · have := h2 y hy
          simp only [Std.TreeSet.contains_insert, Bool.or_eq_false_iff] at this
          exact this.2
      · intro y
        rw [h3]
        simp only [Std.TreeSet.contains_insert, Bool.or_eq_true, List.mem_cons]
        have : (compare x y == Ordering.eq) = true ↔ x = y := by simp
        rw [this]
        constructor
        · rintro (h | rfl | h) <;> simp_all
        · rintro ((rfl | h) | h) <;> simp_all

theorem foldInsert_get {β α : Type} (key : α → String) (val : α → β) :
    ∀ (l : List α) (m : Std.HashMap String β) (k : String) (v : β),
    (l.foldl (fun m x => m.insert (key x) (val x)) m)[k]? = some v →
    (∃ x ∈ l, key x = k ∧ val x = v) ∨ m[k]? = some v
  | [], m, k, v, h => by simpa using h
  | x :: xs, m, k, v, h => by
    simp only [List.foldl_cons] at h
    rcases foldInsert_get key val xs _ k v h with ⟨y, hy, h1, h2⟩ | h
    · exact .inl ⟨y, List.mem_cons_of_mem _ hy, h1, h2⟩
    · rw [Std.HashMap.getElem?_insert] at h
      split at h
      next he =>
        simp only [beq_iff_eq, Option.some.injEq] at he h
        exact .inl ⟨x, List.mem_cons_self .., he, h⟩
      · exact .inr h

/-- What the symbol index records. -/
def SymOK (p : Program) (s : String) : Sym → Prop
  | .global g => g ∈ p.globals.toList ∧ g.symbol = s
  | .function f => f ∈ p.functions.toList ∧ f.symbol = s
  | .string sd => sd ∈ p.strings.toList ∧ sd.symbol = s

theorem buildSyms_ok (p : Program) (s : String) (x : Sym) (h : (buildSyms p)[s]? = some x) :
    SymOK p s x := by
  unfold buildSyms at h
  rcases foldInsert_get (·.symbol) Sym.string _ _ s x h with ⟨sd, hm, h1, rfl⟩ | h
  · exact ⟨hm, h1⟩
  rcases foldInsert_get (·.symbol) Sym.function _ _ s x h with ⟨f, hm, h1, rfl⟩ | h
  · exact ⟨hm, h1⟩
  rcases foldInsert_get (·.symbol) Sym.global _ _ s x h with ⟨g, hm, h1, rfl⟩ | h
  · exact ⟨hm, h1⟩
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

theorem stableB_sound {p : Program} {T : Array Bool} (h : stableB p T = true) : ConstStable p T := by
  intro c C hC hany
  have hc : c < p.composites.size := by
    rcases Nat.lt_or_ge c p.composites.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at hC
  simp only [stableB, List.all_eq_true, List.mem_range] at h
  have := h c hc
  simp only [hC, hany, Bool.not_true, Bool.false_or, beq_iff_eq] at this
  exact this

theorem constTable_stable (p : Program) : ConstStable p (constTable p) := by
  simp only [constTable]
  split
  next h => exact stableB_sound h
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
  vars : ∀ n v, C.vars[n]? = some v → v ∈ C.env.vars ∧ v.name = n
  scope : ∀ x, C.scope.contains x = true ↔ x ∈ C.env.scope
  labels : ∀ x, C.labels.contains x = true ↔ x ∈ C.env.labels.map Prod.fst
  labelsNodup : (C.env.labels.map Prod.fst).Nodup
  consts : ConstStable C.env.prog C.consts

theorem localsFresh_spec {C : Ctx} (hC : C.Valid) {locals : Array String} {sc}
    (h : localsFresh C locals = some sc) :
    BlockLocalsOK C.env locals ∧ ∀ y, sc.contains y = true ↔ y ∈ locals.toList ++ C.env.scope := by
  unfold localsFresh at h
  split at h
  next hall =>
    obtain ⟨h1, h2, h3⟩ := insertFreshT_spec _ _ _ h
    refine ⟨⟨h1, fun x hx => ⟨?_, ?_⟩⟩, ?_⟩
    · intro hs
      have := h2 x hx
      rw [(hC.scope x).2 hs] at this
      simp at this
    · have := List.all_eq_true.1 hall x hx
      rw [Option.isSome_iff_exists] at this
      obtain ⟨v, hv⟩ := this
      exact ⟨v, (hC.vars x v hv).1, (hC.vars x v hv).2⟩
    · intro y
      rw [h3, hC.scope, List.mem_append]
  · simp at h

/-! ## Facts used by the rules -/

theorem not_variablyModified : ∀ ty, ¬ VariablyModified ty := by
  intro ty h
  induction h <;> assumption

theorem jumpVMOK (Γ : Env) (sc : List String) : JumpVMOK Γ sc :=
  fun _ _ ⟨_, _, _, hv⟩ => absurd hv (not_variablyModified _)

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
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · exact .same (of_decide_eq_true h)
      · cases a <;> cases b <;> (try simp at h)
        · exact .intEnum h
        · exact .enumInt h
        · rename_i x y
          obtain ⟨x, xq, xw⟩ := x
          obtain ⟨y, yq, yw⟩ := y
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact .pointer h.1 (ih.1 x y (by simp at hn; omega) h.2)
        · rename_i x l y m
          obtain ⟨x, xq, xw⟩ := x
          obtain ⟨y, yq, yw⟩ := y
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
          exact .array h.1.1 (ih.1 x y (by simp at hn; omega) h.1.2) h.2
        · rename_i f g
          obtain ⟨⟨r, rq, rw⟩, ps, v, pr⟩ := f
          obtain ⟨⟨r', rq', rw'⟩, qs, v', pr'⟩ := g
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
        · rename_i x xs xa y ys ya
          obtain ⟨⟨rfl, rfl⟩, h⟩ := h
          exact .atomic (ih.1 x y (by simp at hn; omega) h)
    · match ps, qs, h with
      | [], [], _ => exact .nil
      | .mk a aq aw :: as, .mk b bq bw :: bs, h =>
        simp only [compatParamsB, Bool.and_eq_true] at h
        exact .cons (ih.1 a b (by simp at hn; omega) h.1) (ih.2 as bs (by simp at hn; omega) h.2)

theorem compatB_sound (t : Target) (p : Program) (a b : CType) (h : compatB t p a b = true) :
    Compatible t p a b :=
  (compatB_sound_aux t p _).1 a b (Nat.lt_succ_self _) h

theorem chainB_pairwise : ∀ (l : List (Int × Int)), (∀ r ∈ l, r.1 ≤ r.2) → chainB l = true →
    l.Pairwise (fun a b => a.2 < b.1)
  | [], _, _ => .nil
  | [_], _, _ => List.pairwise_singleton _ _
  | a :: b :: rest, hl, h => by
    simp only [chainB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hab, hrest⟩ := h
    have ih := chainB_pairwise (b :: rest) (fun r hr => hl r (List.mem_cons_of_mem _ hr)) hrest
    refine List.Pairwise.cons ?_ ih
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hab
    · have hbc := (List.pairwise_cons.1 ih).1 c hc
      have := hl b (by simp)
      omega

theorem rangesDisjoint_sound (rs : List (Int × Int)) (h : rangesDisjointB rs = true) :
    rs.Pairwise fun a b => a.2 < b.1 ∨ b.2 < a.1 := by
  simp only [rangesDisjointB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hle, hc⟩ := h
  have hp := List.mergeSort_perm rs (fun a b => decide (a.1 ≤ b.1))
  have hle' : ∀ r ∈ rs.mergeSort (fun a b => decide (a.1 ≤ b.1)), r.1 ≤ r.2 :=
    fun r hr => hle r (hp.mem_iff.1 hr)
  exact ((chainB_pairwise _ hle' hc).imp Or.inl).perm hp (fun h => h.symm)

theorem casesOK_of (Γ : Env) (cs : List (CaseLabel × List String))
    (h : (rangesDisjointB (cs.filterMap (·.1.range?)) &&
      decide ((cs.filter (·.1 = .dflt)).length ≤ 1)) = true) : CasesOK Γ cs := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨rangesDisjoint_sound _ h.1, h.2, fun c _ => jumpVMOK Γ c.2⟩

/-! ## Context updates -/

theorem Ctx.Valid.enterLoop {C : Ctx} (h : C.Valid) : ({ C with env := C.env.enterLoop } : Ctx).Valid :=
  ⟨h.syms, h.vars, h.scope, h.labels, h.labelsNodup, h.consts⟩

theorem Ctx.Valid.enterSwitch {C : Ctx} (h : C.Valid) (k : IntKind) :
    ({ C with env := C.env.enterSwitch k } : Ctx).Valid :=
  ⟨h.syms, h.vars, h.scope, h.labels, h.labelsNodup, h.consts⟩

theorem Ctx.Valid.enterBlock {C : Ctx} (h : C.Valid) {locals : Array String} {sc}
    (hs : ∀ y, sc.contains y = true ↔ y ∈ locals.toList ++ C.env.scope) :
    ({ C with env := C.env.enterBlock locals, scope := sc } : Ctx).Valid :=
  ⟨h.syms, h.vars, hs, h.labels, h.labelsNodup, h.consts⟩

theorem labels_fresh {C : Ctx} (h : C.Valid) {new : List (String × List String)} {ls}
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

/-! ## Expressions and statements -/

mutual

theorem checkExpr_sound : ∀ (C : Ctx), C.Valid → ∀ (e : Expr), checkExpr C e = .ok () →
    ExprWT C.env e
  | C, hC, .mk (.var (.local n)) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    obtain ⟨hc, h⟩ := h
    split at h
    next v hv =>
      simp only [req_ok, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hcat, hn, hT⟩, hs⟩ := h
      exact .varLocal hc hcat ((hC.scope n).1 hs) (hC.vars n v hv).1 hn hT
    · simp at h
  | C, hC, .mk (.var (.global s)) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    obtain ⟨hc, h⟩ := h
    split at h
    next g hg =>
      simp only [req_ok, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .varGlobal hc h.1.1 (hC.syms s _ hg).1 h.1.2.1 h.1.2.2
        (compatB_sound _ _ _ _ h.2)
    next f hf =>
      simp only [req_ok, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .varFunction hc h.1.1 (hC.syms s _ hf).1 h.1.2.1 h.1.2.2
        (compatB_sound _ _ _ _ h.2)
    · simp at h
  | C, hC, .mk (.intConst v) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .intConst h.1 h.2
  | C, hC, .mk (.floatConst b) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .floatConst h.1 h.2
  | C, hC, .mk (.stringLit s) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    obtain ⟨hc, h⟩ := h
    split at h
    next sd hsd =>
      simp only [req_ok, decide_eq_true_eq] at h
      exact .stringLit hc h.1 (hC.syms s _ hsd).1 h.2.1 h.2.2
    · simp at h
  | C, hC, .mk (.conv k x) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .conv h.1 h.2.1.1 h.2.1.2 (checkExpr_sound C hC x h.2.2)
  | C, hC, .mk (.unary op k x) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .unary h.1 h.2.1 (checkExpr_sound C hC x h.2.2)
  | C, hC, .mk (.logNot x) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .logNot h.1 h.2.1 (checkExpr_sound C hC x h.2.2)
  | C, hC, .mk (.arith op k l r) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .arith h.1 h.2.1 (checkExpr_sound C hC l h.2.2.1) (checkExpr_sound C hC r h.2.2.2)
  | C, hC, .mk (.cmp op k l r) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .cmp h.1 h.2.1 (checkExpr_sound C hC l h.2.2.1) (checkExpr_sound C hC r h.2.2.2)
  | C, hC, .mk (.ptrAdd ptr idx sz sub) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .ptrAdd h.1 h.2.1 (checkExpr_sound C hC ptr h.2.2.1) (checkExpr_sound C hC idx h.2.2.2)
  | C, hC, .mk (.ptrDiff l r sz) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hc, ⟨⟨h1, h2, h3, h4, h5, h6⟩, hm⟩, hl, hr⟩ := h
    exact .ptrDiff hc ⟨h1, h2, h3, h4, h5, h6, ptrPairCompat_sound _ _ _ _ hm⟩
      (checkExpr_sound C hC l hl) (checkExpr_sound C hC r hr)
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
  | C, hC, .mk (.deref x) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .deref h.1 h.2.1 (checkExpr_sound C hC x h.2.2)
  | C, hC, .mk (.addrOf x) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .addrOf h.1 h.2.1 (checkExpr_sound C hC x h.2.2)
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
  | C, hC, .mk (.compoundAssign op k l r ct toC fromC) T cat loc, h => by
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
  | C, hC, .mk (.incDec pre inc l k ct) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    obtain ⟨hc, ⟨hok, hcw⟩, hl⟩ := h
    exact .incDec hc hok (not_constWithin hC.consts hcw) (checkExpr_sound C hC l hl)
  | C, hC, .mk (.ptrIncDec pre inc l sz) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    obtain ⟨hc, ⟨hok, hcw⟩, hl⟩ := h
    exact .ptrIncDec hc hok (not_constWithin hC.consts hcw) (checkExpr_sound C hC l hl)
  | C, hC, .mk (.call fn ⟨args⟩ ft) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .call h.1 h.2.1 (checkExpr_sound C hC fn h.2.2.1) (checkExprs_sound C hC args h.2.2.2)
  | C, hC, .mk (.builtin b ⟨args⟩) T cat loc, h => by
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
  | C, hC, .mk (.atomicLoad x o) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .atomicLoad h.1 h.2.1 (checkExpr_sound C hC x h.2.2)
  | C, hC, .mk (.atomicStore x v o) T cat loc, h => by
    simp only [checkExpr, common, bind_ok, req_ok, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    obtain ⟨hc, ⟨hok, hcw⟩, hx, hv⟩ := h
    exact .atomicStore hc hok (not_constWithin hC.consts hcw) (checkExpr_sound C hC x hx)
      (checkExpr_sound C hC v hv)
  | C, hC, .mk (.atomicExchange x v o) T cat loc, h => by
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
  | C, hC, .mk (.atomicCompareExchange x e d weak s f) T cat loc, h => by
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
        have hC' : ({ C with env := C.env.enterStmtExpr locals ⟨body⟩, scope := sc, labels := ls } :
            Ctx).Valid := ⟨hC.syms, hC.vars, hscope, hlab, (List.map_append ..) ▸ hfresh, hC.consts⟩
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
    simp only [checkStmt] at h
    exact .expr (checkExpr_sound C hC e h)
  | C, hC, loc, .init n ⟨steps⟩, h => by
    simp only [checkStmt] at h
    split at h
    next v hv =>
      simp only [bind_ok, req_ok, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hn, hs⟩, hsteps⟩ := h
      exact .init ((hC.scope n).1 hs) (hC.vars n v hv).1 hn (checkSteps_sound C hC _ loc steps hsteps)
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
  | C, hC, loc, .for cnd step s, h => by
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
      obtain ⟨hcat, he, hcases, hs⟩ := h
      exact .switch hcat hk (checkExpr_sound C hC e he) (casesOK_of _ _ hcases)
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
    simp only [checkStmt, req_ok] at h
    obtain ⟨⟨n', sc⟩, hm, hn⟩ := List.mem_map.1 ((hC.labels n).1 h)
    simp only at hn
    subst hn
    exact .goto hm (jumpVMOK _ sc)
  | C, hC, loc, .break, h => by
    simp only [checkStmt, req_ok] at h
    exact .break h
  | C, hC, loc, .continue, h => by
    simp only [checkStmt, req_ok] at h
    exact .continue h
  | C, hC, loc, .ret none, h => by
    simp only [checkStmt, req_ok, decide_eq_true_eq] at h
    exact .retNone h
  | C, hC, loc, .ret (some e), h => by
    simp only [checkStmt, bind_ok, req_ok, decide_eq_true_eq] at h
    exact .retSome h.1.1 h.1.2 (checkExpr_sound C hC e h.2)
  | C, hC, loc, .null, _ => .null

theorem checkStmts_sound : ∀ (C : Ctx), C.Valid → ∀ (loc : SrcPos) (ss : List Stmt),
    checkStmts C loc ss = .ok () → ∀ s ∈ ss, StmtWT C.env s
  | _, _, _, [], _ => by simp
  | C, hC, loc, s :: ss, h => by
    simp only [checkStmts, bind_ok] at h
    have h1 := checkStmt_sound C hC loc s h.1
    have h2 := checkStmts_sound C hC loc ss h.2
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · exact h2 x hx

end

/-! ## Declarations and programs -/

theorem addrOK_sound {p : Program} {it : DataItem} (h : addrOK (threadLocalSymbols p) it = true) :
    addrNotThreadLocal p it := by
  cases it <;> simp_all [addrOK, addrNotThreadLocal]

theorem checkGlobal_sound {C : Ctx} (hC : C.Valid) (hE : C.env = Env.global C.env.target C.env.prog)
    (g : GlobalVar) (h : checkGlobal C (threadLocalSymbols C.env.prog) g = .ok ()) :
    GlobalWT C.env.target C.env.prog g := by
  simp only [checkGlobal, bind_ok, req_ok, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h5, h4⟩ := h
  refine ⟨h1, fun hs => ?_, fun hd => ?_, fun gi hgi => ?_, fun gi hgi => ?_, fun hs => ?_⟩
  · rcases h2 with h2 | h2
    · simp [h2] at hs
    · exact h2
  · rcases h3 with h3 | h3
    · exact absurd h3 hd
    · exact h3
  · rw [hgi] at h4
    simp only [bind_ok, req_ok, decide_eq_true_eq] at h4
    exact ⟨h4.1, hE ▸ checkExprs_sound C hC _ h4.2.1⟩
  · rw [hgi] at h4
    simp only [bind_ok, req_ok, decide_eq_true_eq, List.all_eq_true] at h4
    exact fun it hit => addrOK_sound (h4.2.2 it hit)
  · rcases h5 with h5 | h5
    · simp [h5] at hs
    · exact h5

theorem checkFunction_sound {C : Ctx} (hC : C.Valid) (f : FunctionDecl)
    (h : checkFunction C f = .ok ()) : FunctionWT C.env.target C.env.prog f := by
  simp only [checkFunction, bind_ok, req_ok, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun hs => ?_, fun b hb => ?_⟩
  · rcases h2 with h2 | h2
    · simp [h2] at hs
    · exact h2
  · rw [hb] at h3
    simp only [bind_ok, req_ok, decide_eq_true_eq, List.all_eq_true, Bool.and_eq_true] at h3
    obtain ⟨hn, hv, hp, hbl, h3⟩ := h3
    split at h3
    next sc ls hsc hls =>
      obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 hn
      obtain ⟨hn', -, -⟩ := insertFresh_spec _ _ _ hs'
      obtain ⟨-, -, hsc'⟩ := insertFreshT_spec _ _ _ hsc
      obtain ⟨hln, -, hls'⟩ := insertFresh_spec _ _ _ hls
      have hV : Ctx.Valid
          { env := Env.ofFunction C.env.target C.env.prog f b, syms := C.syms, consts := C.consts,
            vars := buildVars (Env.ofFunction C.env.target C.env.prog f b).vars, scope := sc,
            labels := ls, fnName := f.name } :=
        ⟨hC.syms, fun n v hv => buildVars_ok _ n v hv, fun x => by simpa using hsc' x,
          fun x => by simpa using hls' x, hln, hC.consts⟩
      exact ⟨hn', hv, hp, hln, hbl, checkStmt_sound _ hV _ _ h3⟩
    · simp at h3
    · simp at h3

theorem global_valid (t : Target) (p : Program) :
    ({ env := Env.global t p, syms := buildSyms p, consts := constTable p } : Ctx).Valid :=
  ⟨fun s x h => buildSyms_ok p s x h, fun n v h => by simp at h, fun x => by simp [Env.global],
    fun x => by simp [Env.global], by simp [Env.global], constTable_stable p⟩

/-- **Soundness of the checker.** -/
theorem checkWellTyped_sound {t : Target} {p : Program} (h : checkWellTyped t p = .ok ()) :
    WellTyped t p := by
  simp only [checkWellTyped, bind_ok, req_ok, reqL_ok, decide_eq_true_eq] at h
  obtain ⟨ht, hs, hc, he, hstr, hg, hf⟩ := h
  have hV := global_valid t p
  refine ⟨ht, ?_, fun C hm => ?_, fun e hm => ?_, fun s hm => ?_, fun g hm => ?_, fun f hm => ?_⟩
  · obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 hs
    exact (insertFresh_spec _ _ _ hs').1
  · have := forAllL_ok hc C hm
    simpa using this
  · have := forAllL_ok he e hm
    simpa using this
  · have := forAllL_ok hstr s hm
    simpa using this
  · exact checkGlobal_sound hV rfl g (forAllL_ok hg g hm)
  · exact checkFunction_sound hV f (forAllL_ok hf f hm)

end LeanCFrontend.Check
