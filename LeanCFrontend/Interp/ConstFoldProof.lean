/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Interp.ConstFoldOps

/-!
# Constant folding: the interpreter evaluates integer constant expressions

`evalRV_iceVal`: for a well-typed integer constant expression `e` whose
evaluation is defined (the specification `Check.iceVal` gives its value
`v`), the interpreter's `evalRV` evaluates `e` to `v` in any state whose
program and target are the expression's, whatever the memory, the objects,
the frame and the access log, given `SizeOf.sizeOf e` steps, using at most
that many and changing nothing else. The target's integer types have at
least one byte (`WidthsOK`).

The proof is by strong induction on the size of `e` (`frag`), proving at
once that `e` evaluates directly (`Evals`) and as a flattened operand of an
enclosing operator (`PlanOK`: the interpreter evaluates the leaves of all
unsequenced operands, in a chosen order, then the nodes that combine their
values). Along the way:

* `iceVal_form`, `mayCall_of_form`: such expressions call no function, so
  the interpreter does not permute their operands (`chooseOrder_pure`);
* `unseq_pure`: operands that log no access raise no unsequenced-access
  error and are evaluated in order;
* `iceVal_repr`: the value of a well-typed integer constant expression is
  representable in its type, so the operands of each operator are in the
  range of its arithmetic, as the per-operator lemmas of
  `ConstFoldOps.lean` need.

`evalIntConstN_iceVal`, the elaborator's side: where `iceVal` gives `e` a
value, `Elab.evalIntConst` folds it to that value, if it folds it at all,
without reporting overflow. `constFold` composes the two into the
theorem PLAN.md states: for a well-typed integer constant expression whose
evaluation is defined, `constEval e = some v` implies that the interpreter
evaluates `e` to `v` in any environment and memory state.

"Evaluation is defined" is the hypothesis that `iceVal` gives a value; it
excludes `INT_MIN % -1`, which the elaborator reports as an overflow, as
GCC does (`foldIntArith_rem_min_neg_one`). Reads of `constexpr` objects do
not occur: the elaborator replaces each with the object's value (C23 6.6p7),
bit-field members' included (of GCC's types of the fields, `IntKind.bits`
for one narrower than its declared type), and `iceVal` gives no value to an
object's.
-/

namespace LeanCFrontend.Interp.ConstFold

open LeanCFrontend.Ast

/-! ## The specification: form, calls, ranges -/

theorem mayCall_of_form (p : Program) (P : Std.HashSet String) :
    ∀ n (e : Expr), SizeOf.sizeOf e < n → Check.iceForm p e = true → mayCall P e = false
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, .mk node T cat loc, hs, hf => by
    have ih := mayCall_of_form p P n
    rw [mayCall]
    cases node <;> (try simp only [Check.iceForm, Bool.false_eq_true] at hf) <;> simp only [Expr.node]
    case builtin b args nm fe =>
      rcases args with ⟨_ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, l⟩⟩⟩⟩⟩ <;>
        (try simp only [Check.iceForm, Bool.false_eq_true, Bool.and_eq_true] at hf)
      · obtain ⟨⟨⟨hb, -⟩, -⟩, hx⟩ := hf
        have hmx := ih x (by simp at hs; omega) hx
        cases b <;> simp [Builtin.bitWidth?] at hb <;> simp [hmx] <;> and_intros <;> rfl
      · cases b <;> simp only [Check.iceForm, Bool.false_eq_true, Bool.and_eq_true] at hf
        obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hz⟩, hx⟩, hy⟩ := hf
        have hmx := ih x (by simp at hs; omega) hx
        have hmy := ih y (by simp at hs; omega) hy
        simp [hmx, hmy, hz]; and_intros <;> rfl
    case conv k x _ _ _ =>
      revert hf
      split
      · intro _; rw [mayCall]; rfl
      · intro hf
        simp only [Bool.and_eq_true] at hf
        exact ih _ (by simp at hs; omega) hf.2.2
    all_goals
      try simp only [Bool.and_eq_true] at hf
      simp at hs
      try simp only [Bool.or_eq_false_iff]
      repeat' apply And.intro
      all_goals
        apply ih _ (by omega)
        first | exact hf | exact hf.1 | exact hf.2 | exact hf.1.1 | exact hf.1.2 | exact hf.2.1 | exact hf.2.2

/-- Integer constant expressions touch no member of a union and no
bit-field, so the interpreter does not explore their order either
(`chooseOrder_pure`). -/
theorem touchesUnion_of_form (p : Program) (cs : Array Composite) :
    ∀ n (e : Expr), SizeOf.sizeOf e < n → Check.iceForm p e = true → touchesUnion cs e = false
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, .mk node T cat loc, hs, hf => by
    have ih := touchesUnion_of_form p cs n
    rw [touchesUnion]
    cases node <;> (try simp only [Check.iceForm, Bool.false_eq_true] at hf) <;> simp only [Expr.node]
    case builtin b args nm fe =>
      rcases args with ⟨_ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, l⟩⟩⟩⟩⟩ <;>
        (try simp only [Check.iceForm, Bool.false_eq_true, Bool.and_eq_true] at hf)
      · obtain ⟨⟨⟨hb, -⟩, -⟩, hx⟩ := hf
        have hmx := ih x (by simp at hs; omega) hx
        cases b <;> simp [Builtin.bitWidth?] at hb <;> simp [hmx] <;> and_intros <;> rfl
      · cases b <;> simp only [Check.iceForm, Bool.false_eq_true, Bool.and_eq_true] at hf
        obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hz⟩, hx⟩, hy⟩ := hf
        have hmx := ih x (by simp at hs; omega) hx
        have hmy := ih y (by simp at hs; omega) hy
        simp [hmx, hmy, hz]
    case conv k x _ _ _ =>
      revert hf
      split
      · intro _; rw [touchesUnion]; rfl
      · intro hf
        simp only [Bool.and_eq_true] at hf
        exact ih _ (by simp at hs; omega) hf.2.2
    all_goals
      try simp only [Bool.and_eq_true] at hf
      simp at hs
      try simp only [Bool.or_eq_false_iff]
      repeat' apply And.intro
      all_goals
        apply ih _ (by omega)
        first | exact hf | exact hf.1 | exact hf.2 | exact hf.1.1 | exact hf.1.2 | exact hf.2.1 | exact hf.2.2

/-- An arm that calls no function is evaluated as an rvalue (`armCarries`). -/
theorem armCarries_of_mayCall (e : Expr) (h : mayCall {} e = false) : armCarries e = false := by
  rcases e with ⟨node, T, cat, loc⟩
  cases node <;> simp only [armCarries, Expr.node]
  rename_i k x fc fe _
  rw [mayCall] at h
  simp only [Expr.node] at h
  simp [h]

theorem iceVal_form (t : Target) (p : Program) :
    ∀ n (e : Expr) (v : Int), SizeOf.sizeOf e < n → Check.iceVal t p e = some v → Check.iceForm p e = true
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, .mk node T cat loc, v, hs, h => by
    have ih := iceVal_form t p n
    cases node <;> (try simp only [Check.iceVal, reduceCtorEq] at h) <;> simp at hs <;>
      (try simp only [Check.iceForm, Bool.and_eq_true])
    case builtin b args nm fe =>
      rcases args with ⟨_ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, l⟩⟩⟩⟩⟩ <;>
        (try simp only [Check.iceVal, Check.iceForm, reduceCtorEq, Bool.and_eq_true] at h ⊢)
      · split at h
        · rename_i w k vx hw hk hvx
          split at h
          · rename_i hxi
            refine ⟨⟨⟨by simp [hw], by simp [Check.isIntegerTy, hk]⟩, hxi⟩, ih _ _ (by simp at hs; omega) hvx⟩
          · simp at h
        · simp at h
      · cases b <;> simp only [Check.iceVal, Check.iceForm, reduceCtorEq, Bool.and_eq_true] at h ⊢
        split at h
        · rename_i k vx vy hk hvx hvy
          split at h
          · rename_i hc
            try simp only [Bool.and_eq_true] at hc
            obtain ⟨⟨hxi, hyi⟩, hz⟩ := hc
            exact ⟨⟨⟨⟨⟨by simp [Check.isIntegerTy, hk], hxi⟩, hyi⟩, hz⟩,
              ih _ _ (by simp at hs; omega) hvx⟩, ih _ _ (by simp at hs; omega) hvy⟩
          · simp at h
        · simp at h
    case intConst => split at h <;> simp_all
    case sizeofType => split at h <;> simp_all
    case alignofType => split at h <;> simp_all
    case conv k x _ _ _ =>
      rcases x with ⟨xn, X, xc, xl⟩
      split at h
      · rename_i hk
        have hk' : Check.iceConvKind k = true := by
          simp only [Check.iceConvKind]; rcases hk with h | h | h | h | h | h <;> simp [h]
        split at h
        · rename_i kt hkt
          have hT : Check.isIntegerTy p T.ty = true := by simp [Check.isIntegerTy, hkt]
          refine ⟨⟨hk', hT⟩, ?_⟩
          cases xn
          case floatConst b =>
            simp only at h ⊢
            split at h
            all_goals first
              | simp at h
              | (rename_i fk _ _
                 have key : ∀ fk, Check.floatToInt t fk kt b = some v →
                     fk = .float ∨ fk = .double ∨ fk = .longDouble := by
                   intro fk; cases fk <;> simp
                 rcases key _ h with rfl | rfl | rfl <;> simp_all)
          all_goals
            simp only at h ⊢
            split at h
            · rename_i v' hv'
              split at h
              · rename_i hi
                rw [Bool.and_eq_true]
                exact ⟨hi, ih _ _ (by omega) hv'⟩
              · simp at h
            · simp at h
        · simp at h
      · simp at h
    case unary op k x =>
      cases hx : Check.iceVal t p x <;> simp [hx] at h
      exact ih _ _ (by omega) hx
    case logNot x =>
      cases hx : Check.iceVal t p x <;> simp [hx] at h
      exact ih _ _ (by omega) hx
    case arith op k a b _ =>
      split at h
      · rename_i va vb ha hb; exact ⟨ih _ _ (by omega) ha, ih _ _ (by omega) hb⟩
      · simp at h
    case cmp op k a b _ =>
      split at h
      · rename_i va vb ha hb; exact ⟨⟨rfl, ih _ _ (by omega) ha⟩, ih _ _ (by omega) hb⟩
      · rename_i va vb ha hb; exact ⟨⟨rfl, ih _ _ (by omega) ha⟩, ih _ _ (by omega) hb⟩
      · simp at h
    case logAnd a b =>
      split at h
      · rename_i ha; split at h
        · rename_i hb; exact ⟨ih _ _ (by omega) ha, hb⟩
        · simp at h
      · rename_i va _ ha; cases hb : Check.iceVal t p b <;> simp [hb] at h
        exact ⟨ih _ _ (by omega) ha, ih _ _ (by omega) hb⟩
      · simp at h
    case logOr a b =>
      split at h
      · rename_i ha; cases hb : Check.iceVal t p b <;> simp [hb] at h
        exact ⟨ih _ _ (by omega) ha, ih _ _ (by omega) hb⟩
      · rename_i va _ ha; split at h
        · rename_i hb; exact ⟨ih _ _ (by omega) ha, hb⟩
        · simp at h
      · simp at h
    case cond c a b =>
      split at h
      · rename_i hc; split at h
        · rename_i ha; exact ⟨⟨ih _ _ (by omega) hc, ha⟩, ih _ _ (by omega) h⟩
        · simp at h
      · rename_i vc _ hc; split at h
        · rename_i hb; exact ⟨⟨ih _ _ (by omega) hc, ih _ _ (by omega) h⟩, hb⟩
        · simp at h
      · simp at h

/-- The arithmetic of an integer kind (`Check.arithKindOf`). -/
def ikind (t : Target) (k : IntKind) : ArithKind :=
  if t.isSigned k then .signed (t.intWidth k) else .unsigned (t.intWidth k)

/-- Integer arithmetic is no floating-point operation: the `fenvAccess`
flag does not change how the interpreter computes it. -/
theorem floatingArith_ikind (t : Target) (k : IntKind) : Ast.Fenv.floatingArith (ikind t k) = false := by
  unfold ikind; split <;> rfl

/-- An integer type is not floating: a conversion to it from an integer
type is no floating-point operation. -/
theorem floatingTy_of_intKindOf {p : Program} {ty : CType} {k : IntKind}
    (h : Check.intKindOf p ty = some k) : Ast.Fenv.floatingTy ty = false := by
  cases ty <;> simp_all [Check.intKindOf, Ast.Fenv.floatingTy]

theorem floatingTy_of_isIntegerTy {p : Program} {ty : CType}
    (h : Check.isIntegerTy p ty = true) : Ast.Fenv.floatingTy ty = false := by
  cases ty <;> simp_all [Check.isIntegerTy, Check.intKindOf, Ast.Fenv.floatingTy]

theorem intWidth_bool (t : Target) : t.intWidth .bool = 1 := rfl

theorem isSigned_bool (t : Target) : t.isSigned .bool = false := rfl

theorem repr_iff (t : Target) (k : IntKind) (v : Int) :
    Check.Representable t k v ↔ InRange (ikind t k) v := by
  simp only [Check.Representable, Check.minVal, Check.maxVal, ikind]
  by_cases hb : k = .bool
  · subst hb; simp [isSigned_bool, intWidth_bool, InRange]; omega
  · simp only [hb, ↓reduceIte]
    cases t.isSigned k <;> simp [InRange] <;> omega

theorem arithKindOf_int (t : Target) (p : Program) (ty : CType) (k : IntKind)
    (h : Check.intKindOf p ty = some k) : Check.arithKindOf t p ty = some (ikind t k) := by
  unfold Check.arithKindOf
  split
  · simp [Check.intKindOf] at h
  · simp [Check.intKindOf] at h
  · simp [Check.intKindOf] at h
  · rw [h]; rfl

theorem intKindOf_erase (p : Program) (ty : CType) :
    Check.intKindOf p ty.erase = Check.intKindOf p ty := by
  cases ty <;> rfl

theorem intKindOf_of_erase (p : Program) (a b : CType) (h : a.erase = b.erase) :
    Check.intKindOf p a = Check.intKindOf p b := by
  rw [← intKindOf_erase p a, h, intKindOf_erase]

theorem checkToBits_lt (w : Nat) (v : Int) : Check.toBits w v < 2 ^ w := by
  rw [← toBits_eq]; exact toBits_lt w v

/-- `a / 2^b` stays in a range around 0. -/
theorem ediv_pow_bounds (a : Int) (n : Nat) :
    (0 ≤ a → 0 ≤ a / 2 ^ n ∧ a / 2 ^ n ≤ a) ∧ (a < 0 → a ≤ a / 2 ^ n ∧ a / 2 ^ n < 0) := by
  have hd : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)
  refine ⟨fun ha => ⟨Int.ediv_nonneg ha (by omega), Int.ediv_le_self _ ha⟩, fun ha => ⟨?_, ?_⟩⟩
  · rw [Int.le_ediv_iff_mul_le hd]
    have := Int.mul_le_mul_of_nonpos_left (show a ≤ 0 by omega) (show 1 ≤ (2 : Int) ^ n by omega)
    simpa using this
  · rw [Int.ediv_lt_iff_lt_mul hd]; simpa using ha

theorem ofBitsSigned_range (w : Nat) (hw : 0 < w) (n : Nat) (hn : n < 2 ^ w) :
    InRange (.signed w) (Check.ofBitsSigned w n) := by
  have hp : (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by rw [← Int.pow_succ']; congr 1; omega
  have hn' : (n : Int) < 2 ^ w := by exact_mod_cast hn
  simp only [Check.ofBitsSigned, InRange]
  split
  · rename_i h; have : ((2 ^ (w - 1) : Nat) : Int) ≤ n := by exact_mod_cast h
    rw [two_pow_cast] at this; omega
  · rename_i h; have : ¬ ((2 ^ (w - 1) : Nat) : Int) ≤ n := by exact_mod_cast h
    rw [two_pow_cast] at this; omega

theorem evalArith_range (k : ArithKind) (op : ArithOp) (a b r : Int)
    (hw : ∀ w, k = .signed w → 0 < w) (ha : InRange k a) (hb : op.isShift = false → InRange k b)
    (h : Check.evalArith k op a b = some r) : InRange k r := by
  cases k <;> simp only [Check.evalArith, reduceCtorEq] at h
  case signed w =>
    have hw := hw w rfl
    cases op <;> simp only [ArithOp.isShift, forall_const] at hb <;> simp only at h
    all_goals first
      | (split at h <;> simp at h; subst h; simp only [InRange]; omega)
      | (simp at h; subst h; exact ofBitsSigned_range w hw _ (Nat.and_lt_two_pow _ (checkToBits_lt _ _)))
      | (simp at h; subst h; exact ofBitsSigned_range w hw _
          (Nat.or_lt_two_pow (checkToBits_lt _ _) (checkToBits_lt _ _)))
      | (simp at h; subst h; exact ofBitsSigned_range w hw _
          (Nat.xor_lt_two_pow (checkToBits_lt _ _) (checkToBits_lt _ _)))
      | skip
    all_goals (repeat' split at h) <;> simp only [Option.map_some, Option.map_none, reduceCtorEq,
      Option.some.injEq] at h
    all_goals subst h; simp only [InRange] at ha hb ⊢
    · omega
    · rename_i hb0 _
      have := tmod_bounds a b hb0
      rcases Int.lt_or_le a 0 with h | h <;> simp_all <;> omega
    · omega
    · have := ediv_pow_bounds a b.toNat
      rcases Int.lt_or_le a 0 with h | h <;> simp_all <;> omega
  case unsigned w =>
    have hm : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
    simp only [InRange] at ha hb ⊢
    cases op <;> simp only [ArithOp.isShift, forall_const] at hb <;> simp only at h
    all_goals (repeat' split at h) <;> simp only [reduceCtorEq, Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hm⟩
      | (have := Nat.and_lt_two_pow (Check.toBits w a) (checkToBits_lt w b)
         exact ⟨by omega, by exact_mod_cast this⟩)
      | (have := Nat.or_lt_two_pow (checkToBits_lt w a) (checkToBits_lt w b)
         exact ⟨by omega, by exact_mod_cast this⟩)
      | (have := Nat.xor_lt_two_pow (checkToBits_lt w a) (checkToBits_lt w b)
         exact ⟨by omega, by exact_mod_cast this⟩)
      | skip
    · have := Int.ediv_nonneg ha.1 hb.1; have := Int.ediv_le_self b ha.1; omega
    · rename_i hb0
      have := Int.emod_nonneg a hb0; have := Int.emod_lt_of_pos a (show 0 < b by omega); omega
    · have := (ediv_pow_bounds a b.toNat).1 ha.1; omega

theorem evalUnary_range (k : ArithKind) (op : UnaryArith) (v r : Int) (hv : InRange k v)
    (h : Check.evalUnary k op v = some r) : InRange k r := by
  cases k <;> cases op <;> simp only [Check.evalUnary, reduceCtorEq] at h <;> simp only [InRange] at hv ⊢
  · split at h <;> simp at h; omega
  · simp at h; omega
  · rename_i w; simp at h; subst h
    have hm : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
    exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hm⟩
  · simp at h; omega

theorem convertInt_range (t : Target) (k : IntKind) (hw : 0 < t.intWidth k) (v : Int) :
    Check.Representable t k (Check.convertInt t k v) := by
  rw [repr_iff]
  simp only [Check.convertInt, Check.maxVal, ikind]
  by_cases hb : k = .bool
  · subst hb; simp [isSigned_bool, intWidth_bool, InRange]; split <;> simp
  · simp only [hb, ↓reduceIte]
    have hm : (0 : Int) < 2 ^ t.intWidth k := Int.pow_pos (by decide)
    have h0 := Int.emod_nonneg v (show (2 : Int) ^ t.intWidth k ≠ 0 by omega)
    have h1 := Int.emod_lt_of_pos v hm
    have hp : (2 : Int) ^ t.intWidth k = 2 * 2 ^ (t.intWidth k - 1) := by
      rw [← Int.pow_succ']; congr 1; omega
    cases t.isSigned k <;> simp only [InRange, Bool.false_eq_true, ↓reduceIte] <;> split <;> omega

theorem floatToInt_range (t : Target) (fk : FloatKind) (k : IntKind) (b : FloatBits) (r : Int)
    (h : Check.floatToInt t fk k b = some r) : Check.Representable t k r := by
  have hfk := floatToInt_supported h
  by_cases hb : k = .bool
  · subst hb; rw [floatToInt_bool _ _ hfk] at h; simp at h; subst h
    simp [Check.Representable, Check.minVal, Check.maxVal]; split <;> simp
  · simp only [Check.floatToInt, hfk, hb, Bool.true_eq_false, ↓reduceIte] at h
    exact LeanCFrontend.Ast.FloatBits.toInt?_range h

/-- Every integer type of the target has at least one byte. -/
def WidthsOK (t : Target) : Prop := ∀ k, k ≠ .bool → 0 < (t.intLayout k).size

theorem width_pos (t : Target) (ht : WidthsOK t) (k : IntKind) : 0 < t.intWidth k := by
  by_cases hb : k = .bool
  · subst hb; rw [intWidth_bool]; decide
  · have := ht k hb
    simp only [Target.intWidth, show (k == IntKind.bool) = false by cases k <;> simp_all <;> rfl]
    cases k <;> simp <;> omega

theorem width_int (t : Target) (ht : WidthsOK t) : 2 ≤ t.intWidth .int := by
  have := ht .int (by decide)
  simp only [Target.intWidth, show (IntKind.int == IntKind.bool) = false from rfl]; simp; omega

theorem repr_bool01 (t : Target) (ht : WidthsOK t) (v : Int) (h : v = 0 ∨ v = 1) :
    Check.Representable t .int v := by
  have hw := width_int t ht
  rw [repr_iff]
  simp only [ikind, show t.isSigned .int = true from rfl, ↓reduceIte, InRange]
  have : (2 : Int) ≤ 2 ^ (t.intWidth .int - 1) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ t.intWidth .int - 1 by omega)
    have : ((2 ^ 1 : Nat) : Int) ≤ ((2 ^ (t.intWidth .int - 1) : Nat) : Int) := by exact_mod_cast this
    simpa [two_pow_cast] using this
  omega

theorem ikind_pos (t : Target) (ht : WidthsOK t) (k : IntKind) :
    ∀ w, ikind t k = .signed w → 0 < w := by
  intro w h; simp only [ikind] at h; split at h <;> simp at h; subst h; exact width_pos t ht k

theorem iceVal_repr (Γ : Check.Env) (ht : WidthsOK Γ.target) :
    ∀ n (e : Expr) (v : Int), SizeOf.sizeOf e < n → Check.ExprWT Γ e →
      Check.iceVal Γ.target Γ.prog e = some v →
      ∃ k, Check.intKindOf Γ.prog e.ty.ty = some k ∧ Check.Representable Γ.target k v
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, e, v, hs, hwt, h => by
    have ih := iceVal_repr Γ ht n
    cases hwt <;> (try simp only [Check.iceVal, reduceCtorEq] at h) <;> simp at hs <;> simp only [Expr.ty]
    case builtin T cat b args nm fe loc _ _ _ =>
      rcases args with ⟨_ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, l⟩⟩⟩⟩⟩ <;>
        (try simp only [Check.iceVal, reduceCtorEq] at h)
      · split at h
        · rename_i w k vx hw hk hvx
          split at h
          · split at h
            · rename_i r hr
              split at h
              · rename_i hrep; simp at h; subst h; exact ⟨k, hk, hrep⟩
              · simp at h
            · simp at h
          · simp at h
        · simp at h
      · cases b <;> simp only [Check.iceVal, reduceCtorEq] at h
        split at h
        · rename_i k vx vy hk hvx hvy
          split at h
          · split at h
            · rename_i hrep; simp at h; subst h; exact ⟨k, hk, hrep⟩
            · simp at h
          · simp at h
        · simp at h
    case sizeofType T cat A v' _ loc hc hok =>
      split at h
      · simp at h; subst h
        obtain ⟨-, hT, -, -, -, hr⟩ := hok
        exact ⟨_, by simp [hT, Check.intKindOf], hr⟩
      · simp at h
    case alignofType T cat A v' _ loc hc hok =>
      split at h
      · simp at h; subst h
        obtain ⟨-, hT, -, -, -, hr⟩ := hok
        exact ⟨_, by simp [hT, Check.intKindOf], hr⟩
      · simp at h
    case intConst T cat v' loc hc hok =>
      split at h
      · rename_i hi
        simp at h; subst h
        simp only [Check.isIntegerTy, Option.isSome_iff_exists] at hi
        obtain ⟨k, hk⟩ := hi
        refine ⟨k, hk, ?_⟩
        obtain ⟨-, hok⟩ := hok
        split at hok
        · rename_i heq; rw [heq] at hk; simp [Check.intKindOf] at hk
        · rw [hk] at hok; exact hok
      · simp at h
    case conv T cat k x fc rp fe loc _ _ _ _ _ hx =>
      split at h
      · split at h
        · rename_i kt hkt
          refine ⟨kt, hkt, ?_⟩
          split at h
          · split at h
            · exact floatToInt_range _ _ _ _ _ h
            · exact floatToInt_range _ _ _ _ _ h
            · simp at h
          · split at h
            · split at h
              · simp at h; subst h; exact convertInt_range _ _ (width_pos _ ht _) _
              · simp at h
            · simp at h
        · simp at h
      · simp at h
    case unary T cat op k x loc _ hok hx =>
      cases hxv : Check.iceVal Γ.target Γ.prog x <;> simp [hxv] at h
      rename_i v'
      obtain ⟨kx, hkx, hr⟩ := ih x v' (by omega) hx hxv
      obtain ⟨-, -, -, hok⟩ := hok
      split at hok
      · rename_i fk hfk
        cases k <;> simp [ArithKind.complexOf?] at hfk <;> simp [Check.evalUnary] at h
      · obtain ⟨-, herase, -, hak, -⟩ := hok
        have hkT : Check.intKindOf Γ.prog T.ty = some kx := by
          rw [intKindOf_of_erase _ _ _ herase, hkx]
        refine ⟨kx, hkT, ?_⟩
        rw [arithKindOf_int _ _ _ _ hkT] at hak
        simp at hak; subst hak
        rw [repr_iff] at hr ⊢
        exact evalUnary_range _ _ _ _ hr h
    case logNot T cat x loc _ hok hx =>
      obtain ⟨-, -, -, hT⟩ := hok
      rw [hT]
      refine ⟨.int, rfl, repr_bool01 _ ht v ?_⟩
      cases hxv : Check.iceVal Γ.target Γ.prog x <;> simp [hxv] at h
      rename_i v'; subst h; split <;> simp
    case arith T cat op k l r fe loc _ hok hl hr =>
      split at h
      · rename_i va vb hla hrb
        obtain ⟨kl, hkl, hrl⟩ := ih l va (by omega) hl hla
        obtain ⟨-, -, -, hok⟩ := hok
        split at hok
        · rename_i fk hfk
          cases k <;> simp [ArithKind.complexOf?] at hfk <;> simp [Check.evalArith] at h
        · obtain ⟨-, -, -, hak, herase, hrr, -⟩ := hok
          have hkT : Check.intKindOf Γ.prog T.ty = some kl := by
            rw [← intKindOf_of_erase _ _ _ herase, hkl]
          refine ⟨kl, hkT, ?_⟩
          rw [arithKindOf_int _ _ _ _ hkT] at hak
          simp at hak; subst hak
          rw [repr_iff] at hrl ⊢
          refine evalArith_range _ _ _ _ _ (ikind_pos _ ht _) hrl ?_ h
          intro hsh
          simp only [hsh, Bool.false_eq_true, ↓reduceIte] at hrr
          obtain ⟨kr, hkr, hrr'⟩ := ih r vb (by omega) hr hrb
          rw [intKindOf_of_erase _ _ _ hrr, hkT] at hkr
          simp at hkr; subst hkr
          exact (repr_iff _ _ _).mp hrr'
      · simp at h
    case cmp T cat op k l r fe loc _ hok hl hr =>
      obtain ⟨-, -, -, hT, -⟩ := hok
      rw [hT]
      refine ⟨.int, rfl, repr_bool01 _ ht v ?_⟩
      split at h <;> simp at h <;> subst h <;> split <;> simp
    case logAnd T cat l r loc _ hok hl hr =>
      obtain ⟨-, -, -, -, -, hT⟩ := hok
      rw [hT]
      refine ⟨.int, rfl, repr_bool01 _ ht v ?_⟩
      split at h
      · split at h <;> simp at h; exact .inl h.symm
      · cases hrv : Check.iceVal Γ.target Γ.prog r <;> simp [hrv] at h
        subst h; split <;> simp
      · simp at h
    case logOr T cat l r loc _ hok hl hr =>
      obtain ⟨-, -, -, -, -, hT⟩ := hok
      rw [hT]
      refine ⟨.int, rfl, repr_bool01 _ ht v ?_⟩
      split at h
      · cases hrv : Check.iceVal Γ.target Γ.prog r <;> simp [hrv] at h
        subst h; split <;> simp
      · split at h <;> simp at h; exact .inr h.symm
      · simp at h
    case cond T cat c a b loc _ hok hc ha hb =>
      obtain ⟨-, -, -, -, -, -, hae, hbe, -⟩ := hok
      split at h
      · split at h
        · obtain ⟨k, hk, hr⟩ := ih b v (by omega) hb h
          exact ⟨k, by rw [← intKindOf_of_erase _ _ _ hbe, hk], hr⟩
        · simp at h
      · split at h
        · obtain ⟨k, hk, hr⟩ := ih a v (by omega) ha h
          exact ⟨k, by rw [← intKindOf_of_erase _ _ _ hae, hk], hr⟩
        · simp at h
      · simp at h

/-! ## Unsequenced evaluation of operands that only use steps -/

theorem any_calls_false (es : Array Expr) (P : Std.HashSet String) (idx : Array Nat)
    (h : ∀ x ∈ es, mayCall P x = false) (hidx : ∀ i ∈ idx, i < es.size) (g : Nat → Bool) :
    ((List.range idx.size).any fun a => (idx.map fun i => mayCall P es[i]!)[a]! && g a) = false := by
  rw [List.any_eq_false]
  intro a ha
  simp only [List.mem_range] at ha
  have hlt := hidx _ (Array.getElem_mem ha)
  rw [getElem!_pos _ a (by simpa using ha)]
  simp only [Array.getElem_map]
  rw [getElem!_pos es _ hlt]
  simp [h _ (Array.getElem_mem hlt)]

theorem any_touchesUnion_false (es : Array Expr) (cs : Array Composite)
    (h : ∀ x ∈ es, touchesUnion cs x = false) : es.any (touchesUnion cs) = false := by
  rw [Array.any_eq_false]
  intro k hk
  rw [h _ (Array.getElem_mem hk)]
  exact Bool.false_ne_true

theorem chooseOrder_pure (es : Array Expr) (nt : Array Bool) (s : IState)
    (h : ∀ x ∈ es, mayCall s.ctx.pureFns x = false)
    (hu : ∀ x ∈ es, touchesUnion s.ctx.prog.composites x = false) :
    chooseOrder es nt s = .ok (List.range es.size).toArray s := by
  unfold chooseOrder
  simp only [bind_apply, get_apply, any_touchesUnion_false es _ hu,
    Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · have hidx : ∀ i ∈ Array.filter (fun x => nt[x]!) (List.range es.size).toArray, i < es.size := by
      intro i hi; have := (Array.mem_filter.mp hi).1; simpa using this
    simp only [any_calls_false es _ _ h hidx, Bool.false_and, Bool.or_false, Bool.not_false, ↓reduceIte]
    rfl

/-- A loop whose body leaves the state as it is. -/
theorem forIn_list_id {α β : Type} (l : List α) (b : β) (f : α → β → M (ForInStep β)) (s : IState)
    (hf : ∀ i ∈ l, f i b s = .ok (.yield b) s) : forIn l b f s = .ok b s := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, bind_apply, hf a (by simp)]
    exact ih fun i hi => hf i (by simp [hi])

/-- A loop whose body only uses up steps. -/
theorem forIn_list_step {α β : Type} (l : List α) (f : α → β → M (ForInStep β)) (g : α → β → β)
    (need : α → Nat) (s0 : IState) (b : β) (s : IState) (hs : s = { s0 with fuel := s.fuel })
    (hfuel : (l.map need).sum ≤ s.fuel)
    (hf : ∀ i ∈ l, ∀ b (s' : IState), s' = { s0 with fuel := s'.fuel } → need i ≤ s'.fuel →
      ∃ c ≤ need i, f i b s' = .ok (.yield (g i b)) { s' with fuel := s'.fuel - c }) :
    ∃ c ≤ (l.map need).sum,
      forIn l b f s = .ok (l.foldl (fun b i => g i b) b) { s with fuel := s.fuel - c } := by
  induction l generalizing b s with
  | nil => exact ⟨0, by simp, by simp only [Nat.sub_zero]; rfl⟩
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at hfuel
    obtain ⟨c, hc, h⟩ := hf a (by simp) b s hs (by omega)
    obtain ⟨c', hc', h'⟩ := ih (g a b) { s with fuel := s.fuel - c } (by rw [hs]) (by simp; omega)
      (fun i hi => hf i (by simp [hi]))
    refine ⟨c + c', by simp; omega, ?_⟩
    rw [List.forIn_cons, bind_apply, h]
    simp only [List.foldl_cons]
    rw [h']
    simp only [Nat.sub_sub]

theorem checkUnseq_empty (loc : SrcPos) (r1 r2 : Nat × Nat) (h : r1.2 ≤ r1.1) (s : IState) :
    checkUnseq loc r1 r2 s = .ok () s := by
  unfold checkUnseq
  simp only [bind_apply, get_apply, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  rw [show (r1.2 - r1.1 + 1 - 1) / 1 = 0 by omega]
  rfl

/-- The results and log ranges `unseq` records, operand by operand. -/
theorem foldl_sets (l : List Nat) (r : Nat → Ev) (L : Nat) (A : Array Ev × Array (Nat × Nat)) :
    let B := l.foldl (fun b i => (b.1.set! i (r i), b.2.set! i (L, L))) A
    B.1.size = A.1.size ∧ (∀ j, j ∈ l → j < A.1.size → B.1[j]? = some (r j)) ∧
      (∀ j, j ∉ l → B.1[j]? = A.1[j]?) ∧
      (∀ (j : Nat) p, B.2[j]? = some p → p = (L, L) ∨ A.2[j]? = some p) := by
  induction l generalizing A with
  | nil => exact ⟨rfl, by simp, by simp, fun _ _ h => .inr h⟩
  | cons a l ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h4, h3⟩ := ih (A.1.set! a (r a), A.2.set! a (L, L))
    simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] at h1 h2 h3 h4 ⊢
    refine ⟨h1, ?_, ?_, ?_⟩
    · intro j hj hlt
      by_cases hl : j ∈ l
      · exact h2 j hl hlt
      · have : j = a := by simp at hj; rcases hj with h | h <;> simp_all
        subst this
        rw [h4 j hl, Array.getElem?_setIfInBounds_self]; simp [hlt]
    · intro j hj
      simp at hj
      rw [h4 j hj.2, Array.getElem?_setIfInBounds_ne (Ne.symm hj.1)]
    · intro j p hp
      rcases h3 j p hp with h | h
      · exact .inl h
      · rw [Array.getElem?_setIfInBounds] at h
        split at h
        · split at h <;> simp at h; exact .inl h.symm
        · exact .inr h

theorem unseq_pure (loc : SrcPos) (es : Array Expr) (thunks : Array (M Ev)) (rf : Bool)
    (r : Nat → Ev) (need : Nat → Nat) (s : IState)
    (hsz : thunks.size = es.size)
    (hcall : ∀ x ∈ es, mayCall s.ctx.pureFns x = false)
    (hun : ∀ x ∈ es, touchesUnion s.ctx.prog.composites x = false)
    (hfuel : ((List.range es.size).map need).sum ≤ s.fuel)
    (hth : ∀ i < es.size, ∀ s' : IState, s' = { s with fuel := s'.fuel } → need i ≤ s'.fuel →
      ∃ c ≤ need i, thunks[i]! s' = .ok (r i) { s' with fuel := s'.fuel - c }) :
    ∃ c ≤ ((List.range es.size).map need).sum, ∃ rs,
      unseq loc es thunks rf s = .ok (rs, s.log.size, s.log.size) { s with fuel := s.fuel - c } ∧
      rs.size = es.size ∧ ∀ i < es.size, rs[i]! = r i := by
  unfold unseq
  simp only [bind_apply, get_apply]
  rw [chooseOrder_pure _ _ _ (by simpa [Array.size_map] using hcall) hun]
  dsimp only
  rw [← Array.forIn_toList, List.toList_toArray]
  obtain ⟨c, hc, hloop⟩ := forIn_list_step (List.range es.size)
    (fun i (__s : Array Ev × Array (Nat × Nat)) => do
      let __do_lift ← get
      let r ← thunks[i]!
      let __do_lift_1 ← get
      pure (ForInStep.yield (__s.fst.set! i r, __s.snd.set! i (__do_lift.log.size, __do_lift_1.log.size))))
    (fun i (b : Array Ev × Array (Nat × Nat)) => (b.1.set! i (r i), b.2.set! i (s.log.size, s.log.size)))
    need s _ s rfl hfuel (by
      intro i hi b s' hs' hn
      simp only [List.mem_range] at hi
      obtain ⟨c, hc, h⟩ := hth i hi s' hs' hn
      refine ⟨c, hc, ?_⟩
      simp only [bind_apply, get_apply, h, pure_apply]
      rw [hs'])
  rw [hloop]
  obtain ⟨h1, h2, -, h3⟩ := foldl_sets (List.range es.size) r s.log.size
    (Array.replicate thunks.size { }, Array.replicate thunks.size (0, 0))
  simp only at h1 h2 h3
  generalize List.foldl _ _ (List.range es.size) = B at h1 h2 h3
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  rw [forIn_list_id]
  · refine ⟨c, hc, B.1, rfl, by simp [h1, hsz], ?_⟩
    intro i hi
    rw [getElem!_def, h2 i (by simpa using hi) (by simp [hsz, hi])]
  · intro i _
    simp only [bind_apply]
    rw [forIn_list_id]
    · rfl
    · intro j _
      simp only [bind_apply]
      rw [checkUnseq_empty]
      · rfl
      · rw [getElem!_def]
        split
        · rename_i p hp
          rcases h3 i p hp with h | h
          · simp [h]
          · simp [Array.getElem?_replicate] at h; simp [← h.2]
        · exact Nat.le_refl _

/-! ## Evaluations that only use steps -/

/-- The size of an expression, which bounds the steps and the recursion
depth its evaluation uses. -/
noncomputable abbrev sz (e : Expr) : Nat := SizeOf.sizeOf e

theorem sz_pos (e : Expr) : 0 < sz e := by
  rcases e with ⟨n, T, c, l⟩; simp only [sz, Expr.mk.sizeOf_spec]; omega

/-- `e` evaluates to `w` in any state of the program and target of `Γ`
with `sz e` steps left and a recursion budget of `2 * sz e`, using at most
`sz e` steps and changing nothing else. -/
def Evals (Γ : Check.Env) (e : Expr) (w : Value) : Prop :=
  ∀ dn (s : IState), s.ctx.prog = Γ.prog → s.ctx.target = Γ.target → 2 * sz e ≤ dn →
    sz e ≤ s.fuel → ∃ c ≤ sz e, Fuel.evalRV dn e s = .ok w { s with fuel := s.fuel - c }

/-- Flattened as an operand (`mkPlan`), `e` contributes leaves `L` (each
evaluating to its value, calling no function) and a plan that, given the
leaves' values, computes `w`, using at most the steps of `e` beyond its
leaves'. -/
def PlanOK (Γ : Check.Env) (e : Expr) (w : Value) : Prop :=
  ∀ ls : Array Expr, ∃ L : List (Expr × Value),
    (mkPlan e ls).2 = ls ++ (L.map Prod.fst).toArray ∧
    (∀ xw ∈ L, Evals Γ xw.1 xw.2 ∧ (∀ P, mayCall P xw.1 = false) ∧ ∀ cs, touchesUnion cs xw.1 = false) ∧
    (L.map (sz ·.1)).sum ≤ sz e ∧
    ∀ dn (vals : Array Value) (s : IState), s.ctx.prog = Γ.prog → s.ctx.target = Γ.target →
      (∀ j (h : j < L.length), vals[ls.size + j]! = L[j].2) →
      sz e ≤ dn → sz e - (L.map (sz ·.1)).sum ≤ s.fuel →
      ∃ c ≤ sz e - (L.map (sz ·.1)).sum,
        Fuel.runPlan dn vals (mkPlan e ls).1 s = .ok w { s with fuel := s.fuel - c }

theorem state_fuel_zero (s : IState) : { s with fuel := s.fuel - 0 } = s := by
  simp only [Nat.sub_zero]

/-- The plan of a node that combines the value of one operand. -/
theorem mkPlan_one {e x : Expr} (h : combinerKids? e = some #[x]) (ls : Array Expr) :
    mkPlan e ls = (.node e #[(mkPlan x ls).1], (mkPlan x ls).2) := by
  rw [mkPlan]
  split
  · rename_i kids hk
    rw [h] at hk; cases hk
    rfl
  · rename_i hk; rw [h] at hk; cases hk

/-- The plan of a node that combines the values of two operands. -/
theorem mkPlan_two {e a b : Expr} (h : combinerKids? e = some #[a, b]) (ls : Array Expr) :
    mkPlan e ls = (.node e #[(mkPlan a ls).1, (mkPlan b (mkPlan a ls).2).1], (mkPlan b (mkPlan a ls).2).2) := by
  rw [mkPlan]
  split
  · rename_i kids hk
    rw [h] at hk; cases hk
    rfl
  · rename_i hk; rw [h] at hk; cases hk

theorem planOK_leaf (Γ : Check.Env) (e : Expr) (w : Value) (hk : combinerKids? e = none)
    (he : Evals Γ e w) (hm : ∀ P, mayCall P e = false) (hu : ∀ cs, touchesUnion cs e = false) :
    PlanOK Γ e w := by
  intro ls
  have hp : mkPlan e ls = (.leaf ls.size, ls.push e) := by
    rw [mkPlan]; split
    · rename_i h; rw [hk] at h; simp at h
    · rfl
  refine ⟨[(e, w)], by simp [hp], by simp [he, hm, hu], by simp, ?_⟩
  intro dn vals s _ _ hv hdn _
  have := sz_pos e
  obtain ⟨d, rfl⟩ : ∃ d, dn = d + 1 := ⟨dn - 1, by omega⟩
  refine ⟨0, by omega, ?_⟩
  rw [hp, Fuel.runPlan]
  have := hv 0 (by simp)
  simp only [Nat.add_zero, List.getElem_cons_zero] at this
  simp only [pure_apply, this, state_fuel_zero]

theorem map_apply {α β : Type} (f : α → β) (x : M α) (s : IState) :
    (f <$> x) s = match x s with | .ok a s' => .ok (f a) s' | .error e s' => .error e s' := by
  rw [map_eq_pure_bind, bind_apply]; cases x s <;> rfl

theorem mapM_two {α β : Type} (f : α → M β) (x y : α) (s : IState) :
    (#[x, y].mapM f) s = (do let a ← f x; let b ← f y; pure #[a, b]) s := by
  rw [Array.mapM_eq_mapM_toList]
  simp only [List.mapM_cons, List.mapM_nil, map_apply, bind_apply, pure_apply]
  cases f x s <;> simp only [] <;> rename_i s1 <;> cases f y s1 <;> rfl

theorem mapM_one {α β : Type} (f : α → M β) (x : α) (s : IState) :
    (#[x].mapM f) s = (do let a ← f x; pure #[a]) s := by
  rw [Array.mapM_eq_mapM_toList]
  simp only [List.mapM_cons, List.mapM_nil, map_apply, bind_apply, pure_apply]
  cases f x s <;> rfl

theorem planOK_node2 (Γ : Check.Env) (e a b : Expr) (wa wb w : Value)
    (hp : ∀ ls, mkPlan e ls =
      (.node e #[(mkPlan a ls).1, (mkPlan b (mkPlan a ls).2).1], (mkPlan b (mkPlan a ls).2).2))
    (hsz : sz a + sz b < sz e) (ha : PlanOK Γ a wa) (hb : PlanOK Γ b wb)
    (hc : ∀ s : IState, s.ctx.prog = Γ.prog → s.ctx.target = Γ.target → combine e #[wa, wb] s = .ok w s)
    (hnb : ∀ bd se r, e.node ≠ .vlaBoundExpr bd se r := by intros; simp [Expr.node]) :
    PlanOK Γ e w := by
  intro ls
  obtain ⟨La, hla, hpa, hsa, hra⟩ := ha ls
  obtain ⟨Lb, hlb, hpb, hsb, hrb⟩ := hb (mkPlan a ls).2
  refine ⟨La ++ Lb, ?_, ?_, ?_, ?_⟩
  · rw [hp, hlb, hla]; simp
  · intro xw hxw; simp only [List.mem_append] at hxw
    rcases hxw with h | h
    · exact hpa xw h
    · exact hpb xw h
  · simp only [List.map_append, List.sum_append]; omega
  · intro dn vals s hpr htg hv hdn hf
    simp only [List.map_append, List.sum_append] at hf ⊢
    obtain ⟨d, rfl⟩ : ∃ d, dn = d + 1 := ⟨dn - 1, by omega⟩
    have hf1 : s.fuel ≠ 0 := by omega
    obtain ⟨ca, hca, hra'⟩ := hra d vals { s with fuel := s.fuel - 1 } hpr htg
      (fun j hj => by
        have := hv j (by simp; omega)
        rwa [List.getElem_append_left hj] at this)
      (by omega) (by simp; omega)
    obtain ⟨cb, hcb, hrb'⟩ := hrb d vals { s with fuel := s.fuel - 1 - ca } hpr htg
      (fun j hj => by
        have := hv (La.length + j) (by simp; omega)
        rw [List.getElem_append_right (by omega)] at this
        simp only [Nat.add_sub_cancel_left] at this
        rw [hla]; simpa [Nat.add_assoc] using this)
      (by omega) (by simp; omega)
    refine ⟨1 + ca + cb, by omega, ?_⟩
    rw [hp, Fuel.runPlan]
    simp only [bind_apply, tick_ok s hf1, mapM_two, hra']
    simp only [Nat.sub_sub] at hrb'
    simp only [Nat.sub_sub, hrb', pure_apply]
    generalize e.node = nd at hnb ⊢
    cases nd <;> first | exact absurd rfl (hnb _ _ _) | exact hc _ hpr htg

theorem sum_range_getElem! {α : Type} [Inhabited α] (L : List α) (f : α → Nat) :
    ((List.range L.length).map (fun i => f L[i]!)).sum = (L.map f).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons,
      List.map_cons, List.sum_cons]
    congr 1

theorem nat_le_sum_of_mem {x : Nat} {l : List Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.mem_cons] at h
    rw [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

theorem evalOperands_two (Γ : Check.Env) (a b : Expr) (wa wb : Value) (ha : PlanOK Γ a wa)
    (hb : PlanOK Γ b wb) (d : Nat) (loc : SrcPos) (s : IState) (hpr : s.ctx.prog = Γ.prog)
    (htg : s.ctx.target = Γ.target) (hd : 2 * (sz a + sz b) + 1 ≤ d) (hf : sz a + sz b ≤ s.fuel) :
    ∃ c ≤ sz a + sz b, ∃ r : Nat × Nat,
      Fuel.evalOperands (d + 1) loc #[a, b] s = .ok (#[wa, wb], r) { s with fuel := s.fuel - c } := by
  obtain ⟨La, hla, hpa, hsa, hra⟩ := ha #[]
  obtain ⟨Lb, hlb, hpb, hsb, hrb⟩ := hb (mkPlan a #[]).2
  have hfold : Array.foldl (fun x e => (x.fst.push (mkPlan e x.snd).fst, (mkPlan e x.snd).snd))
      ((#[] : Array Plan), (#[] : Array Expr)) #[a, b] =
      (#[(mkPlan a #[]).1, (mkPlan b (mkPlan a #[]).2).1], (mkPlan b (mkPlan a #[]).2).2) := rfl
  let L := La ++ Lb
  have hleaves : (mkPlan b (mkPlan a #[]).2).2 = (L.map Prod.fst).toArray := by
    rw [hlb, hla]; simp [L]
  have hmem : ∀ i (h : i < L.length), Evals Γ L[i].1 L[i].2 ∧ (∀ P, mayCall P L[i].1 = false) ∧
      ∀ cs, touchesUnion cs L[i].1 = false := by
    intro i h
    have := List.getElem_mem h
    simp only [L, List.mem_append] at this
    rcases this with h' | h'
    · exact hpa _ h'
    · exact hpb _ h'
  have hsum : (L.map (sz ·.1)).sum ≤ sz a + sz b := by
    simp only [L, List.map_append, List.sum_append]; omega
  -- No leaf calls a function, so the leaves are not interleaved with
  -- floating-point operations (`Fuel.evalInterleaved`).
  have hnc : (L.map Prod.fst).toArray.any (mayCall s.ctx.pureFns) = false := by
    rw [Array.any_eq_false]
    intro i hi
    simp only [List.size_toArray, List.length_map] at hi
    simpa using (hmem i hi).2.1 s.ctx.pureFns
  rw [Fuel.evalOperands]
  simp only [bind_apply]
  rw [hfold]
  simp only
  rw [hleaves]
  simp only [get_apply, hnc, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_apply]
  obtain ⟨c1, hc1, rs, hun, hrs, hrv⟩ := unseq_pure loc (L.map Prod.fst).toArray
    ((L.map Prod.fst).toArray.map fun x => do let v ← Fuel.evalRV d x; pure { v := v })
    false (fun i => { v := L[i]!.2 }) (fun i => sz L[i]!.1) s (by simp)
    (by
      intro x hx
      simp only [List.mem_toArray, List.mem_map] at hx
      obtain ⟨xw, hxw, rfl⟩ := hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxw
      exact (hmem i hi).2.1 _)
    (by
      intro x hx
      simp only [List.mem_toArray, List.mem_map] at hx
      obtain ⟨xw, hxw, rfl⟩ := hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxw
      exact (hmem i hi).2.2 _)
    (by
      simp only [List.size_toArray, List.length_map]
      rw [sum_range_getElem! L (fun xw => sz xw.1)]; omega)
    (by
      intro i hi s' hs' hn
      simp only [List.size_toArray, List.length_map] at hi
      have hpos : (L[i]! : Expr × Value) = L[i] := getElem!_pos L i hi
      rw [hpos] at hn ⊢
      have hs'c : s'.ctx = s.ctx := by rw [hs']
      have hsl : sz L[i].1 ≤ sz a + sz b := by
        have := List.getElem_mem hi
        have h2 : sz L[i].1 ≤ (L.map (sz ·.1)).sum :=
          nat_le_sum_of_mem (List.mem_map.mpr ⟨_, this, rfl⟩)
        omega
      obtain ⟨c, hc, he⟩ := (hmem i hi).1 d s' (by rw [hs'c, hpr]) (by rw [hs'c, htg]) (by omega) hn
      refine ⟨c, hc, ?_⟩
      rw [getElem!_pos _ i (by simpa using hi)]
      simp only [Array.getElem_map, List.getElem_toArray, List.getElem_map, bind_apply, he, pure_apply])
  rw [hun]
  simp only
  simp only [List.size_toArray, List.length_map] at hrs hrv hc1
  rw [sum_range_getElem! L (fun xw => sz xw.1)] at hc1
  have hvals : ∀ i (h : i < L.length), (rs.map (·.v))[i]! = L[i].2 := by
    intro i h
    rw [getElem!_pos _ i (by simp [hrs, h]), Array.getElem_map, ← getElem!_pos rs i (by simp [hrs, h]),
      hrv i h]
    simp only [getElem!_pos L i h]
  have hsa' : (La.map (sz ·.1)).sum + (Lb.map (sz ·.1)).sum = (L.map (sz ·.1)).sum := by
    simp [L, List.map_append, List.sum_append]
  obtain ⟨ca, hca, hra'⟩ := hra d (rs.map (·.v)) { s with fuel := s.fuel - c1 } hpr htg
    (fun j hj => by
      have := hvals j (by simp [L]; omega)
      simp only [L, List.getElem_append_left hj] at this
      simpa using this)
    (by omega) (by simp; omega)
  obtain ⟨cb, hcb, hrb'⟩ := hrb d (rs.map (·.v)) { s with fuel := s.fuel - c1 - ca } hpr htg
    (fun j hj => by
      have := hvals (La.length + j) (by simp [L]; omega)
      simp only [L, List.getElem_append_right (show La.length ≤ La.length + j by omega),
        Nat.add_sub_cancel_left] at this
      rw [hla]; simpa using this)
    (by omega) (by simp; omega)
  refine ⟨c1 + ca + cb, by omega, (s.log.size, s.log.size), ?_⟩
  rw [mapM_two]
  simp only [bind_apply, hra']
  simp only [Nat.sub_sub] at hrb'
  simp only [Nat.sub_sub, hrb', pure_apply]

theorem evalOperands_one (Γ : Check.Env) (a : Expr) (wa : Value) (ha : PlanOK Γ a wa)
    (d : Nat) (loc : SrcPos) (s : IState) (hpr : s.ctx.prog = Γ.prog)
    (htg : s.ctx.target = Γ.target) (hd : 2 * sz a + 1 ≤ d) (hf : sz a ≤ s.fuel) :
    ∃ c ≤ sz a, ∃ r : Nat × Nat,
      Fuel.evalOperands (d + 1) loc #[a] s = .ok (#[wa], r) { s with fuel := s.fuel - c } := by
  obtain ⟨L, hla, hpa, hsa, hra⟩ := ha #[]
  have hfold : Array.foldl (fun x e => (x.fst.push (mkPlan e x.snd).fst, (mkPlan e x.snd).snd))
      ((#[] : Array Plan), (#[] : Array Expr)) #[a] = (#[(mkPlan a #[]).1], (mkPlan a #[]).2) := rfl
  have hleaves : (mkPlan a #[]).2 = (L.map Prod.fst).toArray := by rw [hla]; simp
  have hmem : ∀ i (h : i < L.length), Evals Γ L[i].1 L[i].2 ∧ (∀ P, mayCall P L[i].1 = false) ∧
      ∀ cs, touchesUnion cs L[i].1 = false :=
    fun i h => hpa _ (List.getElem_mem h)
  have hnc : (L.map Prod.fst).toArray.any (mayCall s.ctx.pureFns) = false := by
    rw [Array.any_eq_false]
    intro i hi
    simp only [List.size_toArray, List.length_map] at hi
    simpa using (hmem i hi).2.1 s.ctx.pureFns
  rw [Fuel.evalOperands]
  simp only [bind_apply]
  rw [hfold]
  simp only
  rw [hleaves]
  simp only [get_apply, hnc, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_apply]
  obtain ⟨c1, hc1, rs, hun, hrs, hrv⟩ := unseq_pure loc (L.map Prod.fst).toArray
    ((L.map Prod.fst).toArray.map fun x => do let v ← Fuel.evalRV d x; pure { v := v })
    false (fun i => { v := L[i]!.2 }) (fun i => sz L[i]!.1) s (by simp)
    (by
      intro x hx
      simp only [List.mem_toArray, List.mem_map] at hx
      obtain ⟨xw, hxw, rfl⟩ := hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxw
      exact (hmem i hi).2.1 _)
    (by
      intro x hx
      simp only [List.mem_toArray, List.mem_map] at hx
      obtain ⟨xw, hxw, rfl⟩ := hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxw
      exact (hmem i hi).2.2 _)
    (by
      simp only [List.size_toArray, List.length_map]
      rw [sum_range_getElem! L (fun xw => sz xw.1)]; omega)
    (by
      intro i hi s' hs' hn
      simp only [List.size_toArray, List.length_map] at hi
      have hpos : (L[i]! : Expr × Value) = L[i] := getElem!_pos L i hi
      rw [hpos] at hn ⊢
      have hs'c : s'.ctx = s.ctx := by rw [hs']
      have hsl : sz L[i].1 ≤ sz a := by
        have := List.getElem_mem hi
        have h2 : sz L[i].1 ≤ (L.map (sz ·.1)).sum :=
          nat_le_sum_of_mem (List.mem_map.mpr ⟨_, this, rfl⟩)
        omega
      obtain ⟨c, hc, he⟩ := (hmem i hi).1 d s' (by rw [hs'c, hpr]) (by rw [hs'c, htg]) (by omega) hn
      refine ⟨c, hc, ?_⟩
      rw [getElem!_pos _ i (by simpa using hi)]
      simp only [Array.getElem_map, List.getElem_toArray, List.getElem_map, bind_apply, he, pure_apply])
  rw [hun]
  simp only
  simp only [List.size_toArray, List.length_map] at hrs hrv hc1
  rw [sum_range_getElem! L (fun xw => sz xw.1)] at hc1
  have hvals : ∀ i (h : i < L.length), (rs.map (·.v))[i]! = L[i].2 := by
    intro i h
    rw [getElem!_pos _ i (by simp [hrs, h]), Array.getElem_map, ← getElem!_pos rs i (by simp [hrs, h]),
      hrv i h]
    simp only [getElem!_pos L i h]
  obtain ⟨ca, hca, hra'⟩ := hra d (rs.map (·.v)) { s with fuel := s.fuel - c1 } hpr htg
    (fun j hj => by simpa using hvals j hj)
    (by omega) (by simp; omega)
  refine ⟨c1 + ca, by omega, (s.log.size, s.log.size), ?_⟩
  rw [mapM_one]
  simp only [bind_apply, hra']
  simp only [Nat.sub_sub, pure_apply]

theorem planOK_node1 (Γ : Check.Env) (e x : Expr) (wx w : Value)
    (hp : ∀ ls, mkPlan e ls = (.node e #[(mkPlan x ls).1], (mkPlan x ls).2))
    (hsz : sz x < sz e) (hx : PlanOK Γ x wx)
    (hc : ∀ s : IState, s.ctx.prog = Γ.prog → s.ctx.target = Γ.target → combine e #[wx] s = .ok w s)
    (hnb : ∀ bd se r, e.node ≠ .vlaBoundExpr bd se r := by intros; simp [Expr.node]) :
    PlanOK Γ e w := by
  intro ls
  obtain ⟨L, hl, hpl, hsl, hrl⟩ := hx ls
  refine ⟨L, by rw [hp, hl], hpl, by omega, ?_⟩
  intro dn vals s hpr htg hv hdn hf
  obtain ⟨d, rfl⟩ : ∃ d, dn = d + 1 := ⟨dn - 1, by omega⟩
  have hf1 : s.fuel ≠ 0 := by omega
  obtain ⟨c, hc', hr⟩ := hrl d vals { s with fuel := s.fuel - 1 } hpr htg hv (by omega) (by simp; omega)
  refine ⟨1 + c, by omega, ?_⟩
  rw [hp, Fuel.runPlan]
  simp only [bind_apply, tick_ok s hf1, mapM_one, hr, pure_apply, Nat.sub_sub]
  generalize e.node = nd at hnb ⊢
  cases nd <;> first | exact absurd rfl (hnb _ _ _) | exact hc _ hpr htg

/-- A floating constant (the operand of a cast to an integer type). -/
theorem evals_float (Γ : Check.Env) (b : FloatBits) (X : QualType) (c : ValueCat) (l : SrcPos) :
    Evals Γ (.mk (.floatConst b) X c l) (.float b false) := by
  intro dn s _ _ hdn hf
  have := sz_pos (.mk (.floatConst b) X c l)
  obtain ⟨d, rfl⟩ : ∃ d, dn = d + 1 := ⟨dn - 1, by omega⟩
  refine ⟨1, by omega, ?_⟩
  rw [Fuel.evalRV]
  simp only [bind_apply, tick_ok s (by omega), get_apply, Expr.node, pure_apply]

theorem planOK_float (Γ : Check.Env) (b : FloatBits) (X : QualType) (c : ValueCat) (l : SrcPos) :
    PlanOK Γ (.mk (.floatConst b) X c l) (.float b false) :=
  planOK_leaf Γ _ _ rfl (evals_float Γ b X c l) (fun P => by rw [mayCall]; rfl)
    (fun cs => by rw [touchesUnion]; rfl)

/-- A sequence point after an operand that logged no access changes
nothing. -/
theorem settle_same (s : IState) : settle s.log.size s = .ok () s := by
  simp only [settle, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, Id.run,
    Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  rw [show (s.log.size - s.log.size + 1 - 1) / 1 = 0 by omega]
  rfl

theorem settle_with (s : IState) (f : Nat) :
    settle s.log.size { s with fuel := f } = .ok () { s with fuel := f } := settle_same _

theorem w_le_pow (w : Nat) (hw : 0 < w) : (w : Int) ≤ 2 ^ (w - 1) := by
  have : w - 1 < 2 ^ (w - 1) := Nat.lt_two_pow_self
  have : w ≤ 2 ^ (w - 1) := by omega
  have : ((w : Nat) : Int) ≤ ((2 ^ (w - 1) : Nat) : Int) := by exact_mod_cast this
  rwa [two_pow_cast] at this

/-- The interpreter's arithmetic in the arithmetic of an integer kind. -/
theorem arith_ikind (t : Target) (ht : WidthsOK t) (kl : IntKind) (op : ArithOp) (a b r : Int)
    (loc : SrcPos) (s : IState) (ha : InRange (ikind t kl) a)
    (hb : op.isShift = false → InRange (ikind t kl) b)
    (h : Check.evalArith (ikind t kl) op a b = some r) :
    arith op (ikind t kl) (.int a) (.int b) loc s = .ok (.int r) s := by
  have hb' : InRange (ikind t kl) b := by
    cases hs : op.isShift
    · exact hb hs
    · have hw := width_pos t ht kl
      have hp := w_le_pow _ hw
      have hm : (0 : Int) < 2 ^ t.intWidth kl := Int.pow_pos (by decide)
      have hlt : (t.intWidth kl : Int) < 2 ^ t.intWidth kl := by
        have : t.intWidth kl < 2 ^ t.intWidth kl := Nat.lt_two_pow_self
        have : ((t.intWidth kl : Nat) : Int) < ((2 ^ t.intWidth kl : Nat) : Int) := by exact_mod_cast this
        rwa [two_pow_cast] at this
      simp only [ikind] at h ⊢
      by_cases hsg : t.isSigned kl = true <;> simp only [hsg, ↓reduceIte, Bool.false_eq_true] at h ⊢ <;>
        cases op <;> simp [ArithOp.isShift] at hs <;> simp only [Check.evalArith] at h <;>
        (split at h <;> simp at h) <;> simp only [InRange] <;> omega
  simp only [ikind] at ha hb' h ⊢
  split
  · exact arith_signed _ _ _ _ _ _ _ (width_pos t ht kl) (by simpa [ikind, *] using ha)
      (by simpa [ikind, *] using hb') (by simpa [*] using h)
  · exact arith_unsigned _ _ _ _ _ _ _ (by simpa [ikind, *] using ha)
      (by simpa [ikind, *] using hb') (by simpa [*] using h)

/-- An expression that ticks, evaluates its operand and applies `f`. -/
theorem evals_step1 (Γ : Check.Env) (e x : Expr) (wx w : Value) (f : Value → M Value)
    (hsz : sz x + 1 < sz e)
    (hred : ∀ d (s : IState), s.fuel ≠ 0 →
      Fuel.evalRV (d + 1) e s = (Fuel.evalRV d x >>= f) { s with fuel := s.fuel - 1 })
    (hx : Evals Γ x wx)
    (hf : ∀ s : IState, s.ctx.prog = Γ.prog → s.ctx.target = Γ.target → f wx s = .ok w s) :
    Evals Γ e w := by
  intro dn s hpr htg hdn hfu
  obtain ⟨d, rfl⟩ : ∃ d, dn = d + 1 := ⟨dn - 1, by omega⟩
  rw [hred d s (by omega)]
  obtain ⟨c, hc, he⟩ := hx d { s with fuel := s.fuel - 1 } hpr htg (by omega) (by simp; omega)
  refine ⟨1 + c, by omega, ?_⟩
  rw [bind_apply, he]
  simp only [Nat.sub_sub]
  exact hf _ hpr htg

/-- An expression that ticks, evaluates two unsequenced operands and
applies `f` to their values. -/
theorem evals_step2 (Γ : Check.Env) (e a b : Expr) (wa wb w : Value) (loc : SrcPos)
    (f : Array Value × Nat × Nat → M Value) (hsz : sz a + sz b + 1 < sz e)
    (hred : ∀ d (s : IState), s.fuel ≠ 0 →
      Fuel.evalRV (d + 1) e s = (Fuel.evalOperands d loc #[a, b] >>= f) { s with fuel := s.fuel - 1 })
    (ha : PlanOK Γ a wa) (hb : PlanOK Γ b wb)
    (hf : ∀ r (s : IState), s.ctx.prog = Γ.prog → s.ctx.target = Γ.target → f (#[wa, wb], r) s = .ok w s) :
    Evals Γ e w := by
  intro dn s hpr htg hdn hfu
  obtain ⟨d, rfl⟩ : ∃ d, dn = d + 2 := ⟨dn - 2, by omega⟩
  rw [hred (d + 1) s (by omega)]
  obtain ⟨c, hc, r, he⟩ := evalOperands_two Γ a b wa wb ha hb d loc { s with fuel := s.fuel - 1 }
    hpr htg (by omega) (by simp; omega)
  refine ⟨1 + c, by omega, ?_⟩
  rw [bind_apply, he]
  simp only [Nat.sub_sub]
  exact hf _ _ hpr htg

/-! ## The theorem -/

theorem frag (Γ : Check.Env) (ht : WidthsOK Γ.target) :
    ∀ n (e : Expr) (v : Int), sz e < n → Check.ExprWT Γ e →
      Check.iceVal Γ.target Γ.prog e = some v → Evals Γ e (.int v) ∧ PlanOK Γ e (.int v)
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, e, v, hs, hwt, h => by
    have ih := frag Γ ht n
    have hm : ∀ P, mayCall P e = false := fun P =>
      mayCall_of_form Γ.prog P _ e (Nat.lt_succ_self _)
        (iceVal_form _ _ _ e v (Nat.lt_succ_self _) h)
    have hu : ∀ cs, touchesUnion cs e = false := fun cs =>
      touchesUnion_of_form Γ.prog cs _ e (Nat.lt_succ_self _)
        (iceVal_form _ _ _ e v (Nat.lt_succ_self _) h)
    have hrepr := iceVal_repr Γ ht _ e v (Nat.lt_succ_self _) hwt h
    cases hwt <;> (try simp only [Check.iceVal, reduceCtorEq] at h) <;> simp only [sz] at hs
    case builtin T cat b args nm fe loc hc hok hargs =>
      rcases args with ⟨_ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, l⟩⟩⟩⟩⟩ <;>
        (try simp only [Check.iceVal, reduceCtorEq] at h)
      rotate_left
      · -- An overflow predicate, whose third operand is not evaluated.
        cases b <;> simp only [Check.iceVal, reduceCtorEq] at h
        rename_i op sg w
        have hx : Check.ExprWT Γ x := hargs x (by simp)
        have hy : Check.ExprWT Γ y := hargs y (by simp)
        have hxn : sz x < n := by simp only [sz] at hs ⊢; simp at hs; omega
        have hyn : sz y < n := by simp only [sz] at hs ⊢; simp at hs; omega
        split at h
        · rename_i k vx vy hk hvx hvy
          split at h
          · rename_i hcz
            have hz : z.effectFree = true := by simp_all
            split at h
            · simp at h; subst h
              obtain ⟨hex, hpx⟩ := ih x vx hxn hx hvx
              obtain ⟨hey, hpy⟩ := ih y vy hyn hy hvy
              have he : Evals Γ (.mk (.builtin (.overflowP op sg w) ⟨[x, y, z]⟩ nm fe) T cat loc)
                  (.int (Builtin.overflowPValue op sg w vx vy)) := by
                intro dn s hpr htg hdn hfu
                have hsz : sz x + sz y + 4 ≤ sz (.mk (.builtin (.overflowP op sg w) ⟨[x, y, z]⟩ nm fe) T cat loc) := by
                  simp only [sz]; simp; omega
                obtain ⟨d, rfl⟩ : ∃ d, dn = d + 3 := ⟨dn - 3, by omega⟩
                obtain ⟨c, hc', rr, hev⟩ := evalOperands_two Γ x y (.int vx) (.int vy) hpx hpy d loc
                  { s with fuel := s.fuel - 1 } hpr htg (by omega) (by simp; omega)
                refine ⟨1 + c, by omega, ?_⟩
                rw [Fuel.evalRV]
                simp only [bind_apply, tick_ok s (by omega), get_apply, Expr.node, Expr.loc]
                rw [Fuel.builtin.eq_def]
                simp only [show (⟨[x, y, z]⟩ : Array Expr) = #[x, y, z] from rfl, Array.size,
                  List.length, show (#[x, y, z][2]! : Expr) = z from rfl,
                  show (#[x, y, z][0]! : Expr) = x from rfl, show (#[x, y, z][1]! : Expr) = y from rfl,
                  hz, ↓reduceIte, hev, bind_apply, forceInt, pure_apply, Nat.sub_sub,
                  show (#[Value.int vx, Value.int vy][0]! : Value) = Value.int vx from rfl,
                  show (#[Value.int vx, Value.int vy][1]! : Value) = Value.int vy from rfl]
              exact ⟨he, planOK_leaf Γ _ _ rfl he hm hu⟩
            · simp at h
          · simp at h
        · simp at h
      have hx : Check.ExprWT Γ x := hargs x (by simp)
      have hxn : sz x < n := by simp only [sz] at hs ⊢; simp at hs; omega
      split at h
      · rename_i w k vx hw hk hvx
        split at h
        · split at h
          · rename_i r hr
            split at h
            · simp at h; subst h
              obtain ⟨hex, hpx⟩ := ih x vx hxn hx hvx
              have he : Evals Γ (.mk (.builtin b ⟨[x]⟩ nm fe) T cat loc) (.int r) := by
                intro dn s hpr htg hdn hfu
                have hsz : sz x + 4 ≤ sz (.mk (.builtin b ⟨[x]⟩ nm fe) T cat loc) := by
                  simp only [sz]; simp; omega
                obtain ⟨d, rfl⟩ : ∃ d, dn = d + 3 := ⟨dn - 3, by omega⟩
                obtain ⟨c, hc', rr, hev⟩ := evalOperands_one Γ x (.int vx) hpx d loc
                  { s with fuel := s.fuel - 1 } hpr htg (by omega) (by simp; omega)
                refine ⟨1 + c, by omega, ?_⟩
                rw [Fuel.evalRV]
                simp only [bind_apply, tick_ok s (by omega), get_apply, Expr.node, Expr.loc]
                cases b <;> simp [Builtin.bitWidth?] at hw <;> subst hw <;> rw [Fuel.builtin.eq_def] <;>
                  simp only [show (⟨[x]⟩ : Array Expr) = #[x] from rfl, hev, bind_apply, forceInt,
                    pure_apply, Nat.sub_sub, Array.getElem!_eq_getD,
                    show (#[Value.int vx].getD 0 default) = Value.int vx from rfl, toBits_eq, hr]
              exact ⟨he, planOK_leaf Γ _ _ (by cases b <;> first | rfl | simp [Builtin.bitWidth?] at hw) he hm hu⟩
            · simp at h
          · simp at h
        · simp at h
      · simp at h
    case sizeofType T cat A v' m loc hc hok =>
      split at h
      · simp at h; subst h
        have he : Evals Γ (.mk (.sizeofType A v' m) T cat loc) (.int v') := by
          intro dn s _ _ hdn hf
          have := sz_pos (.mk (.sizeofType A v' m) T cat loc)
          obtain ⟨d, rfl⟩ : ∃ d, dn = d + 1 := ⟨dn - 1, by omega⟩
          refine ⟨1, by omega, ?_⟩
          rw [Fuel.evalRV]
          simp [bind_apply, tick_ok s (by omega), get_apply, map_apply, Expr.node, Expr.ty, QualType.ty]
        exact ⟨he, planOK_leaf Γ _ _ rfl he hm hu⟩
      · simp at h
    case alignofType T cat A v' m loc hc hok =>
      split at h
      · simp at h; subst h
        have he : Evals Γ (.mk (.alignofType A v' m) T cat loc) (.int v') := by
          intro dn s _ _ hdn hf
          have := sz_pos (.mk (.alignofType A v' m) T cat loc)
          obtain ⟨d, rfl⟩ : ∃ d, dn = d + 1 := ⟨dn - 1, by omega⟩
          refine ⟨1, by omega, ?_⟩
          rw [Fuel.evalRV]
          simp [bind_apply, tick_ok s (by omega), get_apply, map_apply, Expr.node, Expr.ty, QualType.ty]
        exact ⟨he, planOK_leaf Γ _ _ rfl he hm hu⟩
      · simp at h
    case intConst T cat v' loc hc hok =>
      split at h
      · rename_i hi
        simp at h; subst h
        have he : Evals Γ (.mk (.intConst v') T cat loc) (.int v') := by
          intro dn s _ _ hdn hf
          have := sz_pos (.mk (.intConst v') T cat loc)
          obtain ⟨d, rfl⟩ : ∃ d, dn = d + 1 := ⟨dn - 1, by omega⟩
          simp only [Check.isIntegerTy, Option.isSome_iff_exists] at hi
          obtain ⟨k, hk⟩ := hi
          refine ⟨1, by omega, ?_⟩
          rw [Fuel.evalRV]
          rcases T with ⟨ty, q, w⟩
          cases ty <;> simp [Check.intKindOf, QualType.ty] at hk <;>
            simp [bind_apply, tick_ok s (by omega), get_apply, map_apply, Expr.node, Expr.ty, QualType.ty]
        exact ⟨he, planOK_leaf Γ _ _ rfl he hm hu⟩
      · simp at h
    case conv T cat k x fc rp fe loc hc hcat hconv _hflag _hrp hx =>
      have hsz : sz x + 1 < sz (.mk (.conv k x fc fe rp) T cat loc) := by simp [sz]; omega
      have hxn : sz x < n := by have := hsz; simp only [sz] at this hs ⊢; omega
      split at h
      · rename_i hk6
        split at h
        · rename_i kt hkt
          have hTf : Ast.Fenv.floatingTy T.ty = false := floatingTy_of_intKindOf hkt
          have hplan : ∀ ls, mkPlan (.mk (.conv k x fc fe rp) T cat loc) ls =
              (.node (.mk (.conv k x fc fe rp) T cat loc) #[(mkPlan x ls).1], (mkPlan x ls).2) := by
            intro ls; refine mkPlan_one ?_ ls
            rcases hk6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp only [combinerKids?, Expr.node, Expr.ty, hTf, Bool.and_false, Bool.false_eq_true,
                ↓reduceIte]
          let cv : Value → M Value := fun v =>
            if runtimeFloatConv x T.ty then convertE fe x.ty.ty T.ty v loc else convert x.ty.ty T.ty v loc
          have hred : ∀ d (s : IState), s.fuel ≠ 0 → Fuel.evalRV (d + 1) (.mk (.conv k x fc fe rp) T cat loc) s =
              (Fuel.evalRV d x >>= cv) { s with fuel := s.fuel - 1 } := by
            intro d s hs0
            rw [Fuel.evalRV]
            rcases hk6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp only [bind_apply, tick_ok s hs0, get_apply, Expr.node, Expr.ty, Expr.loc] <;> rfl
          have hcomb : ∀ wx (s : IState),
              combine (.mk (.conv k x fc fe rp) T cat loc) #[wx] s = cv wx s := by
            intro wx s; rcases hk6 with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          have key : ∃ wx, Evals Γ x wx ∧ PlanOK Γ x wx ∧ ∀ s : IState, s.ctx.prog = Γ.prog →
              s.ctx.target = Γ.target → cv wx s = .ok (.int v) s := by
            split at h
            · rename_i b X c l
              have hrt : runtimeFloatConv (.mk (.floatConst b) X c l) T.ty = false := by
                simp [runtimeFloatConv, Expr.node, hTf]
              split at h
              · rename_i fk hXty
                refine ⟨.float b false, evals_float Γ b X c l, planOK_float Γ b X c l, fun s hpr htg => ?_⟩
                simp only [cv, hrt, Bool.false_eq_true, ↓reduceIte, Expr.ty]; rw [hXty]
                exact convert_float fk T.ty kt b v loc s (by rw [hpr]; exact hkt) (by rw [htg]; exact h)
              · rename_i fk hXty
                refine ⟨.float b false, evals_float Γ b X c l, planOK_float Γ b X c l, fun s hpr htg => ?_⟩
                simp only [cv, hrt, Bool.false_eq_true, ↓reduceIte, Expr.ty]; rw [hXty]
                exact convert_float fk T.ty kt b v loc s (by rw [hpr]; exact hkt) (by rw [htg]; exact h)
              · simp at h
            · split at h
              · rename_i v' hv'
                split at h
                · rename_i hi
                  have hrt : runtimeFloatConv x T.ty = false := by
                    simp [runtimeFloatConv, hTf, floatingTy_of_isIntegerTy hi]
                  simp at h; subst h
                  obtain ⟨hex, hpx⟩ := ih x v' hxn hx hv'
                  refine ⟨.int v', hex, hpx, fun s hpr htg => ?_⟩
                  simp only [cv, hrt, Bool.false_eq_true, ↓reduceIte]
                  rw [convert_int _ _ kt _ _ s (by rw [hpr]; exact hkt) (by rw [htg]; exact width_pos _ ht _),
                    htg]
                · simp at h
              · simp at h
          obtain ⟨wx, hex, hpx, hcv⟩ := key
          exact ⟨evals_step1 Γ _ x wx _ _ hsz hred hex hcv,
            planOK_node1 Γ _ x wx _ hplan (by omega) hpx (fun s hpr htg => by rw [hcomb]; exact hcv s hpr htg)⟩
        · simp at h
      · simp at h
    case unary T cat op k x loc hc hok hx =>
      have hsz : sz x + 1 < sz (.mk (.unary op k x) T cat loc) := by simp [sz]; omega
      have hxn : sz x < n := by have := hsz; simp only [sz] at this hs ⊢; omega
      cases hxv : Check.iceVal Γ.target Γ.prog x <;> simp [hxv] at h
      rename_i v'
      obtain ⟨hex, hpx⟩ := ih x v' hxn hx hxv
      obtain ⟨kx, hkx, hr⟩ := iceVal_repr Γ ht _ x v' (by omega) hx hxv
      obtain ⟨-, -, -, hok⟩ := hok
      split at hok
      · rename_i fk hfk
        cases k <;> simp [ArithKind.complexOf?] at hfk <;> simp [Check.evalUnary] at h
      · obtain ⟨-, herase, -, hak, -⟩ := hok
        have hkT : Check.intKindOf Γ.prog T.ty = some kx := by
          rw [intKindOf_of_erase _ _ _ herase, hkx]
        rw [arithKindOf_int _ _ _ _ hkT] at hak
        simp at hak; subst hak
        have hop : ∀ s, unaryOp op (ikind Γ.target kx) (.int v') loc s = .ok (.int v) s := fun s =>
          unaryOp_of_evalUnary _ _ _ _ _ s (ikind_pos _ ht _) ((repr_iff _ _ _).mp hr) h
        have hred : ∀ d (s : IState), s.fuel ≠ 0 →
            Fuel.evalRV (d + 1) (.mk (.unary op (ikind Γ.target kx) x) T cat loc) s =
            (Fuel.evalRV d x >>= fun w => unaryOp op (ikind Γ.target kx) w loc)
              { s with fuel := s.fuel - 1 } := by
          intro d s hs0
          rw [Fuel.evalRV]
          simp only [bind_apply, tick_ok s hs0, get_apply, Expr.node, Expr.loc]
        have hplan : ∀ ls, mkPlan (.mk (.unary op (ikind Γ.target kx) x) T cat loc) ls =
            (.node (.mk (.unary op (ikind Γ.target kx) x) T cat loc) #[(mkPlan x ls).1],
              (mkPlan x ls).2) := by
          intro ls; rw [mkPlan]; simp only [combinerKids?, Expr.node]; rfl
        exact ⟨evals_step1 Γ _ x _ _ _ hsz hred hex (fun s _ _ => hop s),
          planOK_node1 Γ _ x _ _ hplan (by omega) hpx (fun s _ _ => hop s)⟩
    case logNot T cat x loc hc hok hx =>
      have hsz : sz x + 1 < sz (.mk (.logNot x) T cat loc) := by simp [sz]; omega
      have hxn : sz x < n := by have := hsz; simp only [sz] at this hs ⊢; omega
      cases hxv : Check.iceVal Γ.target Γ.prog x <;> simp [hxv] at h
      rename_i v'
      subst h
      obtain ⟨hex, hpx⟩ := ih x v' hxn hx hxv
      have hop : ∀ s, (truthOfE x.ty.ty (.int v') loc >>= fun b => pure (Value.int (if b then 0 else 1))) s =
          .ok (.int (if v' = 0 then 1 else 0)) s := by
        intro s; rw [bind_apply, truthOfE_int]
        by_cases h0 : v' = 0 <;> simp [h0, pure_apply]
      have hred : ∀ d (s : IState), s.fuel ≠ 0 →
          Fuel.evalRV (d + 1) (.mk (.logNot x) T cat loc) s =
          (Fuel.evalRV d x >>= fun w => truthOfE x.ty.ty w loc >>= fun b => pure (Value.int (if b then 0 else 1)))
            { s with fuel := s.fuel - 1 } := by
        intro d s hs0
        rw [Fuel.evalRV]
        simp only [bind_apply, tick_ok s hs0, get_apply, Expr.node, Expr.loc]
      have hplan : ∀ ls, mkPlan (.mk (.logNot x) T cat loc) ls =
          (.node (.mk (.logNot x) T cat loc) #[(mkPlan x ls).1], (mkPlan x ls).2) := by
        intro ls; rw [mkPlan]; simp only [combinerKids?, Expr.node]; rfl
      exact ⟨evals_step1 Γ _ x _ _ _ hsz hred hex (fun s _ _ => hop s),
        planOK_node1 Γ _ x _ _ hplan (by omega) hpx (fun s _ _ => by rw [← hop s]; rfl)⟩
    case arith T cat op k l r fe loc hc hok hl hr =>
      have hsz : sz l + sz r + 1 < sz (.mk (.arith op k l r fe) T cat loc) := by simp [sz]; omega
      have hln : sz l < n := by have := hsz; simp only [sz] at this hs ⊢; omega
      have hrn : sz r < n := by have := hsz; simp only [sz] at this hs ⊢; omega
      split at h
      · rename_i va vb hla hrb
        obtain ⟨hel, hpl⟩ := ih l va hln hl hla
        obtain ⟨her, hpr⟩ := ih r vb hrn hr hrb
        obtain ⟨kl, hkl, hrl⟩ := iceVal_repr Γ ht _ l va (by omega) hl hla
        obtain ⟨-, -, -, hok⟩ := hok
        split at hok
        · rename_i fk hfk
          cases k <;> simp [ArithKind.complexOf?] at hfk <;> simp [Check.evalArith] at h
        · obtain ⟨-, -, -, hak, herase, hrr, -⟩ := hok
          have hkT : Check.intKindOf Γ.prog T.ty = some kl := by
            rw [← intKindOf_of_erase _ _ _ herase, hkl]
          rw [arithKindOf_int _ _ _ _ hkT] at hak
          simp at hak; subst hak
          have hop : ∀ s, arith op (ikind Γ.target kl) (.int va) (.int vb) loc s = .ok (.int v) s := by
            intro s
            refine arith_ikind _ ht _ _ _ _ _ _ _ ((repr_iff _ _ _).mp hrl) ?_ h
            intro hsh
            simp only [hsh, Bool.false_eq_true, ↓reduceIte] at hrr
            obtain ⟨kr, hkr, hrr'⟩ := iceVal_repr Γ ht _ r vb (by omega) hr hrb
            rw [intKindOf_of_erase _ _ _ hrr, hkT] at hkr
            simp at hkr; subst hkr
            exact (repr_iff _ _ _).mp hrr'
          have hred : ∀ d (s : IState), s.fuel ≠ 0 →
              Fuel.evalRV (d + 1) (.mk (.arith op (ikind Γ.target kl) l r fe) T cat loc) s =
              (Fuel.evalOperands d loc #[l, r] >>= fun res =>
                arith op (ikind Γ.target kl) res.1[0]! res.1[1]! loc) { s with fuel := s.fuel - 1 } := by
            intro d s hs0
            rw [Fuel.evalRV]
            simp only [bind_apply, tick_ok s hs0, get_apply, Expr.node, Expr.loc, arithF,
              floatingArith_ikind, Bool.false_eq_true, ↓reduceIte]
          have hplan : ∀ ls, mkPlan (.mk (.arith op (ikind Γ.target kl) l r fe) T cat loc) ls =
              (.node (.mk (.arith op (ikind Γ.target kl) l r fe) T cat loc)
                #[(mkPlan l ls).1, (mkPlan r (mkPlan l ls).2).1], (mkPlan r (mkPlan l ls).2).2) := by
            intro ls; refine mkPlan_two ?_ ls
            simp only [combinerKids?, Expr.node, floatingArith_ikind, Bool.and_false, Bool.false_eq_true,
              ↓reduceIte]
          exact ⟨evals_step2 Γ _ l r _ _ _ loc _ hsz hred hpl hpr (fun _ s _ _ => hop s),
            planOK_node2 Γ _ l r _ _ _ hplan (by omega) hpl hpr (fun s _ _ => by
              simp only [combine, Expr.node, Expr.loc, arithF, floatingArith_ikind, Bool.false_eq_true,
                ↓reduceIte]; exact hop s)⟩
      · simp at h
    case cmp T cat op k l r fe loc hc hok hl hr =>
      have hsz : sz l + sz r + 1 < sz (.mk (.cmp op k l r fe) T cat loc) := by simp [sz]; omega
      have hln : sz l < n := by have := hsz; simp only [sz] at this hs ⊢; omega
      have hrn : sz r < n := by have := hsz; simp only [sz] at this hs ⊢; omega
      have key : ∀ va vb, Check.iceVal Γ.target Γ.prog l = some va →
          Check.iceVal Γ.target Γ.prog r = some vb → ((∃ w, k = .signed w) ∨ (∃ w, k = .unsigned w)) →
          v = (if Check.evalCmp op va vb then 1 else 0) →
          Evals Γ (.mk (.cmp op k l r fe) T cat loc) (.int v) ∧ PlanOK Γ (.mk (.cmp op k l r fe) T cat loc) (.int v) := by
        intro va vb hla hrb hk hv
        subst hv
        have hkf : Ast.Fenv.floatingCmp k = false := by rcases hk with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl
        obtain ⟨hel, hpl⟩ := ih l va hln hl hla
        obtain ⟨her, hpr⟩ := ih r vb hrn hr hrb
        have hop : ∀ s, (Interp.compare op k (.int va) (.int vb) loc >>= fun b =>
            pure (Value.int (if b then 1 else 0))) s = .ok (.int (if Check.evalCmp op va vb then 1 else 0)) s := by
          intro s; rw [bind_apply, compare_of_evalCmp _ _ _ _ _ _ hk]; rfl
        have hred : ∀ d (s : IState), s.fuel ≠ 0 →
            Fuel.evalRV (d + 1) (.mk (.cmp op k l r fe) T cat loc) s =
            (Fuel.evalOperands d loc #[l, r] >>= fun res =>
              Interp.compare op k res.1[0]! res.1[1]! loc >>= fun b => pure (Value.int (if b then 1 else 0)))
              { s with fuel := s.fuel - 1 } := by
          intro d s hs0
          rw [Fuel.evalRV]
          simp only [bind_apply, tick_ok s hs0, get_apply, Expr.node, Expr.loc, compareF, hkf,
            Bool.false_eq_true, ↓reduceIte]
        have hplan : ∀ ls, mkPlan (.mk (.cmp op k l r fe) T cat loc) ls =
            (.node (.mk (.cmp op k l r fe) T cat loc)
              #[(mkPlan l ls).1, (mkPlan r (mkPlan l ls).2).1], (mkPlan r (mkPlan l ls).2).2) := by
          intro ls; refine mkPlan_two ?_ ls
          simp only [combinerKids?, Expr.node, hkf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨evals_step2 Γ _ l r _ _ _ loc _ hsz hred hpl hpr (fun _ s _ _ => hop s),
          planOK_node2 Γ _ l r _ _ _ hplan (by omega) hpl hpr (fun s _ _ => by
            rw [← hop s]; simp only [combine, Expr.node, Expr.loc, compareF, hkf, Bool.false_eq_true,
              ↓reduceIte]; rfl)⟩
      split at h
      · rename_i w va vb hla hrb; simp at h; exact key va vb hla hrb (.inl ⟨w, rfl⟩) h.symm
      · rename_i w va vb hla hrb; simp at h; exact key va vb hla hrb (.inr ⟨w, rfl⟩) h.symm
      · simp at h
    case logAnd T cat l r loc hc hok hl hr =>
      have hsz : sz l + sz r + 1 < sz (.mk (.logAnd l r) T cat loc) := by simp [sz]; omega
      have hln : sz l < n := by have := hsz; simp only [sz] at this hs ⊢; omega
      have hrn : sz r < n := by have := hsz; simp only [sz] at this hs ⊢; omega
      have he : Evals Γ (.mk (.logAnd l r) T cat loc) (.int v) := by
        intro dn s hpr htg hdn hfu
        obtain ⟨d, rfl⟩ : ∃ d, dn = d + 1 := ⟨dn - 1, by omega⟩
        split at h
        · rename_i hla
          split at h
          · simp at h; subst h
            obtain ⟨hel, -⟩ := ih l 0 hln hl hla
            obtain ⟨cl, hcl, hel'⟩ := hel d { s with fuel := s.fuel - 1 } hpr htg (by omega) (by simp; omega)
            refine ⟨1 + cl, by omega, ?_⟩
            rw [Fuel.evalRV]
            simp only [bind_apply, tick_ok s (by omega), get_apply, Expr.node, Expr.loc, hel', truthOfE_int]
            rw [settle_with]
            simp [pure_apply, Nat.sub_sub]
          · simp at h
        · rename_i va hva0 hla
          cases hrb : Check.iceVal Γ.target Γ.prog r <;> simp [hrb] at h
          rename_i vb
          subst h
          obtain ⟨hel, -⟩ := ih l va hln hl hla
          obtain ⟨her, -⟩ := ih r vb hrn hr hrb
          obtain ⟨cl, hcl, hel'⟩ := hel d { s with fuel := s.fuel - 1 } hpr htg (by omega) (by simp; omega)
          obtain ⟨cr, hcr, her'⟩ := her d { s with fuel := s.fuel - 1 - cl } hpr htg (by omega) (by simp; omega)
          refine ⟨1 + cl + cr, by omega, ?_⟩
          rw [Fuel.evalRV]
          simp only [bind_apply, tick_ok s (by omega), get_apply, Expr.node, Expr.loc, hel', truthOfE_int]
          rw [settle_with]
          simp only [show (va != 0) = true by simpa using hva0, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, bind_apply]
          rw [her']
          simp only [truthOfE_int, pure_apply, Nat.sub_sub]
          by_cases h0 : vb = 0 <;> simp [h0]
        · simp at h
      exact ⟨he, planOK_leaf Γ _ _ rfl he hm hu⟩
    case logOr T cat l r loc hc hok hl hr =>
      have hsz : sz l + sz r + 1 < sz (.mk (.logOr l r) T cat loc) := by simp [sz]; omega
      have hln : sz l < n := by have := hsz; simp only [sz] at this hs ⊢; omega
      have hrn : sz r < n := by have := hsz; simp only [sz] at this hs ⊢; omega
      have he : Evals Γ (.mk (.logOr l r) T cat loc) (.int v) := by
        intro dn s hpr htg hdn hfu
        obtain ⟨d, rfl⟩ : ∃ d, dn = d + 1 := ⟨dn - 1, by omega⟩
        split at h
        · rename_i hla
          cases hrb : Check.iceVal Γ.target Γ.prog r <;> simp [hrb] at h
          rename_i vb
          subst h
          obtain ⟨hel, -⟩ := ih l 0 hln hl hla
          obtain ⟨her, -⟩ := ih r vb hrn hr hrb
          obtain ⟨cl, hcl, hel'⟩ := hel d { s with fuel := s.fuel - 1 } hpr htg (by omega) (by simp; omega)
          obtain ⟨cr, hcr, her'⟩ := her d { s with fuel := s.fuel - 1 - cl } hpr htg (by omega) (by simp; omega)
          refine ⟨1 + cl + cr, by omega, ?_⟩
          rw [Fuel.evalRV]
          simp only [bind_apply, tick_ok s (by omega), get_apply, Expr.node, Expr.loc, hel', truthOfE_int]
          rw [settle_with]
          simp only [show ((0 : Int) != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, bind_apply]
          rw [her']
          simp only [truthOfE_int, pure_apply, Nat.sub_sub]
          by_cases h0 : vb = 0 <;> simp [h0]
        · rename_i va hva0 hla
          split at h
          · simp at h; subst h
            obtain ⟨hel, -⟩ := ih l va hln hl hla
            obtain ⟨cl, hcl, hel'⟩ := hel d { s with fuel := s.fuel - 1 } hpr htg (by omega) (by simp; omega)
            refine ⟨1 + cl, by omega, ?_⟩
            rw [Fuel.evalRV]
            simp only [bind_apply, tick_ok s (by omega), get_apply, Expr.node, Expr.loc, hel', truthOfE_int]
            rw [settle_with]
            simp only [show (va != 0) = true by simpa using hva0, ↓reduceIte, pure_apply, Nat.sub_sub]
          · simp at h
        · simp at h
      exact ⟨he, planOK_leaf Γ _ _ rfl he hm hu⟩
    case cond T cat c a b loc hc' hok hcw ha hb =>
      have hsz : sz c + sz a + sz b + 1 < sz (.mk (.cond c a b) T cat loc) := by simp [sz]; omega
      have hcn : sz c < n := by have := hsz; simp only [sz] at this hs ⊢; omega
      have han : sz a < n := by have := hsz; simp only [sz] at this hs ⊢; omega
      have hbn : sz b < n := by have := hsz; simp only [sz] at this hs ⊢; omega
      have he : Evals Γ (.mk (.cond c a b) T cat loc) (.int v) := by
        intro dn s hpr htg hdn hfu
        obtain ⟨d, rfl⟩ : ∃ d, dn = d + 1 := ⟨dn - 1, by omega⟩
        split at h
        · rename_i hcv
          split at h
          · obtain ⟨hec, -⟩ := ih c 0 hcn hcw hcv
            obtain ⟨heb, -⟩ := ih b v hbn hb h
            obtain ⟨cc, hcc, hec'⟩ := hec d { s with fuel := s.fuel - 1 } hpr htg (by omega) (by simp; omega)
            obtain ⟨cb, hcb, heb'⟩ := heb d { s with fuel := s.fuel - 1 - cc } hpr htg (by omega)
              (by simp; omega)
            refine ⟨1 + cc + cb, by omega, ?_⟩
            rw [Fuel.evalRV]
            simp only [bind_apply, tick_ok s (by omega), get_apply, Expr.node, Expr.loc, hec', truthOfE_int]
            rw [settle_with]
            simp only [show ((0 : Int) != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
            have hab : armCarries b = false := by
              have := hm {}; rw [mayCall] at this; simp only [Expr.node, Bool.or_eq_false_iff] at this
              exact armCarries_of_mayCall b this.2
            simp only [hab, Bool.false_eq_true, ↓reduceIte]
            rw [heb']
            simp only [Nat.sub_sub, Nat.add_assoc]
          · simp at h
        · rename_i vc hvc0 hcv
          split at h
          · obtain ⟨hec, -⟩ := ih c vc hcn hcw hcv
            obtain ⟨hea, -⟩ := ih a v han ha h
            obtain ⟨cc, hcc, hec'⟩ := hec d { s with fuel := s.fuel - 1 } hpr htg (by omega) (by simp; omega)
            obtain ⟨ca, hca, hea'⟩ := hea d { s with fuel := s.fuel - 1 - cc } hpr htg (by omega)
              (by simp; omega)
            refine ⟨1 + cc + ca, by omega, ?_⟩
            rw [Fuel.evalRV]
            simp only [bind_apply, tick_ok s (by omega), get_apply, Expr.node, Expr.loc, hec', truthOfE_int]
            rw [settle_with]
            simp only [show (vc != 0) = true by simpa using hvc0, ↓reduceIte]
            have haa : armCarries a = false := by
              have := hm {}; rw [mayCall] at this; simp only [Expr.node, Bool.or_eq_false_iff] at this
              exact armCarries_of_mayCall a this.1.2
            simp only [haa, Bool.false_eq_true, ↓reduceIte]
            rw [hea']
            simp only [Nat.sub_sub, Nat.add_assoc]
          · simp at h
        · simp at h
      exact ⟨he, planOK_leaf Γ _ _ rfl he hm hu⟩

/-- **Constant folding, the interpreter's side.** A well-typed integer
constant expression `e` whose evaluation is defined (`Check.iceVal` gives
its value `v`) evaluates to `v` in any interpreter state whose program and
target are `Γ`'s, whatever its memory, objects, frame and access log, given
`SizeOf.sizeOf e` steps; it uses at most that many and changes nothing
else. -/
theorem evalRV_iceVal (Γ : Check.Env) (ht : WidthsOK Γ.target) (e : Expr) (v : Int)
    (hwt : Check.ExprWT Γ e) (hv : Check.iceVal Γ.target Γ.prog e = some v)
    (s : IState) (hp : s.ctx.prog = Γ.prog) (htg : s.ctx.target = Γ.target)
    (hf : SizeOf.sizeOf e ≤ s.fuel) :
    ∃ c ≤ SizeOf.sizeOf e, evalRV e s = .ok (.int v) { s with fuel := s.fuel - c } := by
  obtain ⟨he, -⟩ := frag Γ ht _ e v (Nat.lt_succ_self _) hwt hv
  obtain ⟨c, hc, h⟩ := he (8 * (s.fuel + 1)) s hp htg (by simp only [sz] at hf ⊢; omega) hf
  exact ⟨c, hc, by simp only [evalRV, depthBudget, bind_apply, get_apply, pure_apply, h]⟩

/-! ## The elaborator's side -/

section ElabSide
open LeanCFrontend.Elab

theorem ceval_bind_ok {α β : Type} (m : CEval α) (k : α → CEval β) (f : Bool) (r : β) (f' : Bool)
    (h : (m >>= k).run f = .ok (r, f')) : ∃ a f1, m.run f = .ok (a, f1) ∧ (k a).run f1 = .ok (r, f') := by
  simp only [StateT.run, bind, StateT.bind] at h
  cases hm : m f with
  | error e => simp [hm, Except.bind] at h
  | ok p => exact ⟨p.1, p.2, by simp [StateT.run, hm], by simp [hm, Except.bind] at h; exact h⟩

theorem ceval_pure_ok {α : Type} (a : α) (f : Bool) (r : α) (f' : Bool)
    (h : (pure a : CEval α).run f = .ok (r, f')) : r = a ∧ f = f' := by
  simp [StateT.run, pure, StateT.pure, Except.pure] at h; exact ⟨h.1.symm, h.2⟩

theorem ceval_ok_inj {α : Type} (m : CEval α) (f : Bool) (a r : α) (f' : Bool)
    (h1 : m.run f = .ok (a, f)) (h2 : m.run f = .ok (r, f')) : r = a ∧ f = f' := by
  rw [h1] at h2; simp at h2; exact ⟨h2.1.symm, h2.2⟩

/-- The elaborator's state describes `Γ`'s target and enumerations. -/
structure Agrees (Γ : Check.Env) (s : Elab.State) : Prop where
  target : s.target = Γ.target
  enums : s.enums = Γ.prog.enums

theorem intKindOf_agree (Γ : Check.Env) (s : Elab.State) (hs : Agrees Γ s) (ty : CType) :
    Elab.intKindOf? s ty = Check.intKindOf Γ.prog ty := by
  cases ty <;> simp [Elab.intKindOf?, Check.intKindOf, hs.enums]

theorem foldIntArith_ikind_ok (t : Target) (ht : WidthsOK t) (kl : IntKind) (pos : SrcPos) (op : ArithOp)
    (a b v : Int) (f : Bool) (ha : InRange (ikind t kl) a)
    (hb : op.isShift = false → InRange (ikind t kl) b)
    (h : Check.evalArith (ikind t kl) op a b = some v) :
    (foldIntArith pos op (ikind t kl) a b).run f = .ok (v, f) := by
  have hp := ikind_pos t ht kl
  revert ha hb h hp
  simp only [ikind]
  split
  · intro ha hb h hp; exact foldIntArith_signed_ok pos op _ a b v f (hp _ rfl) ha hb h
  · intro ha hb h _; exact foldIntArith_unsigned_ok pos op _ a b v f ha hb h

/-- The elaborator folds an integer constant expression whose evaluation is
defined to its value, if it folds it at all, and reports no overflow (the
flag is as it was): by strong induction on the size, as `frag`. -/
theorem evalIntConstN_iceVal (Γ : Check.Env) (s : Elab.State) (hs : Agrees Γ s) (ht : WidthsOK Γ.target) :
    ∀ n (e : Expr) (v : Int), sz e < n → Check.ExprWT Γ e →
      Check.iceVal Γ.target Γ.prog e = some v →
      ∀ fuel f r f', (evalIntConstN fuel s e).run f = .ok (r, f') → r = v ∧ f = f'
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, e, v, hs', hwt, h => by
    have ih := evalIntConstN_iceVal Γ s hs ht n
    intro fuel f res f' he
    cases hwt <;> (try simp only [Check.iceVal, reduceCtorEq] at h) <;> simp only [sz] at hs' <;>
      rw [evalIntConstN] at he <;> dsimp only [Expr.node, Expr.ty, Expr.loc] at he
    case builtin T cat b args nm fe loc hc hok hargs =>
      rcases args with ⟨_ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, l⟩⟩⟩⟩⟩ <;>
        (try simp only [Check.iceVal, reduceCtorEq] at h)
      rotate_left
      · cases b <;> simp only [Check.iceVal, reduceCtorEq] at h
        rename_i op sg w
        have hx : Check.ExprWT Γ x := hargs x (by simp)
        have hy : Check.ExprWT Γ y := hargs y (by simp)
        have hxn : sz x < n := by simp at hs'; simp only [sz]; omega
        have hyn : sz y < n := by simp at hs'; simp only [sz]; omega
        split at h
        · rename_i k vx vy hk hvx hvy
          split at h
          · rename_i hcz
            have hz : z.effectFree = true := by simp_all
            split at h
            · simp at h; subst h
              simp only [Builtin.bitWidth?, hz, ↓reduceIte] at he
              obtain ⟨a, f1, ha, he1⟩ := ceval_bind_ok _ _ _ _ _ he
              obtain ⟨rfl, rfl⟩ := ih x vx hxn hx hvx fuel f a f1 ha
              obtain ⟨b', f2, hb', he2⟩ := ceval_bind_ok _ _ _ _ _ he1
              obtain ⟨rfl, rfl⟩ := ih y vy hyn hy hvy fuel f b' f2 hb'
              obtain ⟨rfl, rfl⟩ := ceval_pure_ok _ _ _ _ he2
              exact ⟨rfl, rfl⟩
            · simp at h
          · simp at h
        · simp at h
      have hx : Check.ExprWT Γ x := hargs x (by simp)
      have hxn : sz x < n := by simp at hs'; simp only [sz]; omega
      split at h
      · rename_i w k vx hw hk hvx
        split at h
        · split at h
          · rename_i r hr
            split at h
            · simp at h; subst h
              simp only [hw] at he
              obtain ⟨a, f1, ha, he1⟩ := ceval_bind_ok _ _ _ _ _ he
              obtain ⟨rfl, rfl⟩ := ih x vx hxn hx hvx fuel f a f1 ha
              have : (a % (2 ^ w : Int)).toNat = Check.toBits w a := rfl
              simp only [this, hr] at he1
              obtain ⟨rfl, rfl⟩ := ceval_pure_ok _ _ _ _ he1
              exact ⟨rfl, rfl⟩
            · simp at h
          · simp at h
        · simp at h
      · simp at h
    case intConst T cat v' loc hc hok =>
      split at h
      · simp at h; subst h; exact ceval_pure_ok _ _ _ _ he
      · simp at h
    case sizeofType T cat A v' _ loc hc hok =>
      split at h
      · simp at h; subst h; exact ceval_pure_ok _ _ _ _ he
      · simp at h
    case alignofType T cat A v' _ loc hc hok =>
      split at h
      · simp at h; subst h; exact ceval_pure_ok _ _ _ _ he
      · simp at h
    case conv T cat k x fc rp fe loc hc hcat hconv _hflag _hrp hx =>
      have hxn : sz x < n := by simp at hs'; simp only [sz]; omega
      split at h
      · rename_i hk6
        split at h
        · rename_i kt hkt
          have hkt' : Elab.intKindOf? s T.ty = some kt := by rw [intKindOf_agree Γ s hs, hkt]
          rcases x with ⟨xn, X, xc, xl⟩
          split at h
          · -- A floating constant, cast to an integer type or converted to `_Bool`.
            rename_i _ bits X' c' l' hxeq
            simp only [Expr.mk.injEq] at hxeq; obtain ⟨rfl, rfl, rfl, rfl⟩ := hxeq
            split at h
            · rename_i fk hXty
              have hfk := floatToInt_supported h
              have hl : (!Elab.floatSupported s.target fk) = false := by
                simp [Elab.floatSupported, hs.target, hfk]
              dsimp only at he; simp only [hkt', hXty] at he
              simp only [show (ConvKind.cast != ConvKind.cast) = false from rfl, hl, Bool.false_eq_true,
                ↓reduceIte] at he
              by_cases hb : kt = .bool
              · subst hb
                simp only [show (IntKind.bool == IntKind.bool) = true from rfl, ↓reduceIte] at he
                obtain ⟨rfl, rfl⟩ := ceval_pure_ok _ _ _ _ he
                rw [floatToInt_bool _ fk hfk] at h
                refine ⟨?_, rfl⟩; simpa using h
              · simp only [kind_beq_bool, hb, decide_false, Bool.false_eq_true, ↓reduceIte] at he
                rw [floatToInt_int _ fk hfk kt hb, ← hs.target] at h
                simp only [h] at he
                obtain ⟨rfl, rfl⟩ := ceval_pure_ok _ _ _ _ he
                exact ⟨rfl, rfl⟩
            · rename_i fk hXty
              have hfk := floatToInt_supported h
              have hl : (!Elab.floatSupported s.target fk) = false := by
                simp [Elab.floatSupported, hs.target, hfk]
              dsimp only at he; simp only [hkt', hXty, hl, Bool.false_eq_true, ↓reduceIte] at he
              simp only [Check.ConvOK, Check.ConvPairOK] at hconv
              obtain ⟨-, -, -, hTb⟩ := hconv
              rw [hTb] at hkt; simp [Check.intKindOf] at hkt; subst hkt
              obtain ⟨rfl, rfl⟩ := ceval_pure_ok _ _ _ _ he
              rw [floatToInt_bool _ fk hfk] at h
              refine ⟨?_, rfl⟩; simpa using h
            · simp at h
          · rename_i hnf
            split at h
            · rename_i v' hxv
              split at h
              · rename_i hI
                simp at h; subst h
                have hI' : X.ty.isInteger = true := by
                  revert hI; simp only [Expr.ty]
                  cases X.ty <;> simp [Check.isIntegerTy, Check.intKindOf, CType.isInteger]
                rcases hk6 with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at he <;>
                  simp only [hkt'] at he <;> split at he
                all_goals first
                  | exact (hnf _ _ _ _ rfl).elim
                  | (rename_i hh; simp only [Prod.mk.injEq] at hh; obtain ⟨rfl, -⟩ := hh
                     exact (hnf _ _ _ _ rfl).elim)
                  | (simp only [hI', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at he
                     obtain ⟨a, f1, ha, he1⟩ := ceval_bind_ok _ _ _ _ _ he
                     obtain ⟨rfl, rfl⟩ := ih _ v' hxn hx hxv fuel f a f1 ha
                     obtain ⟨rfl, rfl⟩ := ceval_pure_ok _ _ _ _ he1
                     first
                       | (rw [wrapTo_eq, hs.target]; exact ⟨rfl, rfl⟩)
                       | (simp only [Check.ConvOK, Check.ConvPairOK] at hconv
                          obtain ⟨-, -, -, hTb⟩ := hconv
                          rw [hTb] at hkt; simp [Check.intKindOf] at hkt; subst hkt
                          by_cases h0 : a = 0 <;> simp [Check.convertInt, h0]))
              · simp at h
            · simp at h
        · simp at h
      · simp at h
    case unary T cat op k x loc hc hok hx =>
      have hxn : sz x < n := by simp at hs'; simp only [sz]; omega
      cases hxv : Check.iceVal Γ.target Γ.prog x <;> simp [hxv] at h
      rename_i v'
      obtain ⟨a, f1, ha, he1⟩ := ceval_bind_ok _ _ _ _ _ he
      obtain ⟨rfl, rfl⟩ := ih x v' hxn hx hxv fuel f a f1 ha
      obtain ⟨kx, hkx, hr⟩ := iceVal_repr Γ ht _ x a (by omega) hx hxv
      obtain ⟨-, -, -, hok⟩ := hok
      split at hok
      · rename_i fk hfk
        cases k <;> simp [ArithKind.complexOf?] at hfk <;> simp [Check.evalUnary] at h
      · obtain ⟨-, herase, -, hak, -⟩ := hok
        have hkT : Check.intKindOf Γ.prog T.ty = some kx := by
          rw [intKindOf_of_erase _ _ _ herase, hkx]
        rw [arithKindOf_int _ _ _ _ hkT] at hak
        simp at hak; subst hak
        cases op <;> exact ceval_ok_inj _ _ _ _ _ (unary_ok _ _ a v f ((repr_iff _ _ _).mp hr) h) he1
    case logNot T cat x loc hc hok hx =>
      have hxn : sz x < n := by simp at hs'; simp only [sz]; omega
      cases hxv : Check.iceVal Γ.target Γ.prog x <;> simp [hxv] at h
      rename_i v'
      subst h
      obtain ⟨a, f1, ha, he1⟩ := ceval_bind_ok _ _ _ _ _ he
      obtain ⟨rfl, rfl⟩ := ih x v' hxn hx hxv fuel f a f1 ha
      obtain ⟨rfl, rfl⟩ := ceval_pure_ok _ _ _ _ he1
      by_cases h0 : a = 0 <;> simp [h0]
    case arith T cat op k l r fe loc hc hok hl hr =>
      have hln : sz l < n := by simp at hs'; simp only [sz]; omega
      have hrn : sz r < n := by simp at hs'; simp only [sz]; omega
      split at h
      · rename_i va vb hla hrb
        obtain ⟨a, f1, ha, he1⟩ := ceval_bind_ok _ _ _ _ _ he
        obtain ⟨rfl, rfl⟩ := ih l va hln hl hla fuel f a f1 ha
        obtain ⟨b, f2, hb, he2⟩ := ceval_bind_ok _ _ _ _ _ he1
        obtain ⟨rfl, rfl⟩ := ih r vb hrn hr hrb fuel f b f2 hb
        obtain ⟨kl, hkl, hrl⟩ := iceVal_repr Γ ht _ l a (by omega) hl hla
        obtain ⟨-, -, -, hok⟩ := hok
        split at hok
        · rename_i fk hfk
          cases k <;> simp [ArithKind.complexOf?] at hfk <;> simp [Check.evalArith] at h
        · obtain ⟨-, -, -, hak, herase, hrr, -⟩ := hok
          have hkT : Check.intKindOf Γ.prog T.ty = some kl := by
            rw [← intKindOf_of_erase _ _ _ herase, hkl]
          rw [arithKindOf_int _ _ _ _ hkT] at hak
          simp at hak; subst hak
          refine ceval_ok_inj _ _ _ _ _
            (foldIntArith_ikind_ok _ ht kl loc op a b v f ((repr_iff _ _ _).mp hrl) ?_ h) he2
          intro hsh
          simp only [hsh, Bool.false_eq_true, ↓reduceIte] at hrr
          obtain ⟨kr, hkr, hrr'⟩ := iceVal_repr Γ ht _ r b (by omega) hr hrb
          rw [intKindOf_of_erase _ _ _ hrr, hkT] at hkr
          simp at hkr; subst hkr
          exact (repr_iff _ _ _).mp hrr'
      · simp at h
    case cmp T cat op k l r fe loc hc hok hl hr =>
      have hln : sz l < n := by simp at hs'; simp only [sz]; omega
      have hrn : sz r < n := by simp at hs'; simp only [sz]; omega
      have key : ∀ va vb, Check.iceVal Γ.target Γ.prog l = some va →
          Check.iceVal Γ.target Γ.prog r = some vb → v = (if Check.evalCmp op va vb then 1 else 0) →
          res = v ∧ f = f' := by
        intro va vb hla hrb hv
        subst hv
        obtain ⟨a, f1, ha, he1⟩ := ceval_bind_ok _ _ _ _ _ he
        obtain ⟨rfl, rfl⟩ := ih l va hln hl hla fuel f a f1 ha
        obtain ⟨b, f2, hb, he2⟩ := ceval_bind_ok _ _ _ _ _ he1
        obtain ⟨rfl, rfl⟩ := ih r vb hrn hr hrb fuel f b f2 hb
        obtain ⟨rfl, rfl⟩ := ceval_pure_ok _ _ _ _ he2
        refine ⟨?_, rfl⟩; cases op <;> simp [Check.evalCmp]
      split at h
      · rename_i w va vb hla hrb; simp at h; exact key va vb hla hrb h.symm
      · rename_i w va vb hla hrb; simp at h; exact key va vb hla hrb h.symm
      · simp at h
    case logAnd T cat l r loc hc hok hl hr =>
      have hln : sz l < n := by simp at hs'; simp only [sz]; omega
      have hrn : sz r < n := by simp at hs'; simp only [sz]; omega
      obtain ⟨a, f1, ha, he1⟩ := ceval_bind_ok _ _ _ _ _ he
      split at h
      · rename_i hla
        obtain ⟨rfl, rfl⟩ := ih l 0 hln hl hla fuel f a f1 ha
        split at h
        · simp at h; subst h
          simp only [show ((0 : Int) == 0) = true from rfl, ↓reduceIte] at he1
          exact ceval_pure_ok _ _ _ _ he1
        · simp at h
      · rename_i va hva0 hla
        obtain ⟨rfl, rfl⟩ := ih l va hln hl hla fuel f a f1 ha
        cases hrb : Check.iceVal Γ.target Γ.prog r <;> simp [hrb] at h
        rename_i vb
        subst h
        simp only [show (a == 0) = false by simpa using hva0, Bool.false_eq_true, ↓reduceIte] at he1
        obtain ⟨b, f2, hb, he2⟩ := ceval_bind_ok _ _ _ _ _ he1
        obtain ⟨rfl, rfl⟩ := ih r vb hrn hr hrb fuel f b f2 hb
        obtain ⟨rfl, rfl⟩ := ceval_pure_ok _ _ _ _ he2
        by_cases h0 : b = 0 <;> simp [h0]
      · simp at h
    case logOr T cat l r loc hc hok hl hr =>
      have hln : sz l < n := by simp at hs'; simp only [sz]; omega
      have hrn : sz r < n := by simp at hs'; simp only [sz]; omega
      obtain ⟨a, f1, ha, he1⟩ := ceval_bind_ok _ _ _ _ _ he
      split at h
      · rename_i hla
        obtain ⟨rfl, rfl⟩ := ih l 0 hln hl hla fuel f a f1 ha
        cases hrb : Check.iceVal Γ.target Γ.prog r <;> simp [hrb] at h
        rename_i vb
        subst h
        simp only [show ((0 : Int) != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at he1
        obtain ⟨b, f2, hb, he2⟩ := ceval_bind_ok _ _ _ _ _ he1
        obtain ⟨rfl, rfl⟩ := ih r vb hrn hr hrb fuel f b f2 hb
        obtain ⟨rfl, rfl⟩ := ceval_pure_ok _ _ _ _ he2
        by_cases h0 : b = 0 <;> simp [h0]
      · rename_i va hva0 hla
        obtain ⟨rfl, rfl⟩ := ih l va hln hl hla fuel f a f1 ha
        split at h
        · simp at h; subst h
          simp only [show (a != 0) = true by simpa using hva0, ↓reduceIte] at he1
          exact ceval_pure_ok _ _ _ _ he1
        · simp at h
      · simp at h
    case cond T cat c a b loc hc hok hcw haw hbw =>
      have hcn : sz c < n := by simp at hs'; simp only [sz]; omega
      have han : sz a < n := by simp at hs'; simp only [sz]; omega
      have hbn : sz b < n := by simp at hs'; simp only [sz]; omega
      obtain ⟨x, f1, hx, he1⟩ := ceval_bind_ok _ _ _ _ _ he
      split at h
      · rename_i hcv
        obtain ⟨rfl, rfl⟩ := ih c 0 hcn hcw hcv fuel f x f1 hx
        split at h
        · simp only [show ((0 : Int) != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at he1
          exact ih b v hbn hbw h fuel f res f' he1
        · simp at h
      · rename_i vc hvc0 hcv
        obtain ⟨rfl, rfl⟩ := ih c vc hcn hcw hcv fuel f x f1 hx
        split at h
        · simp only [show (x != 0) = true by simpa using hvc0, ↓reduceIte] at he1
          exact ih a v han haw h fuel f res f' he1
        · simp at h
      · simp at h

end ElabSide

/-- The elaborator's constant folding, as the constant-folding check uses
it: the value of `e` when `Elab.evalIntConst` folds it without overflow. -/
def constEval (s : Elab.State) (e : Expr) : Option Int :=
  match (Elab.evalIntConst s e).run false with
  | .ok (v, false) => some v
  | _ => none

/-- **Constant folding, the elaborator's side.** -/
theorem constEval_iceVal (Γ : Check.Env) (s : Elab.State) (hs : Agrees Γ s) (ht : WidthsOK Γ.target)
    (e : Expr) (v v' : Int) (hwt : Check.ExprWT Γ e)
    (hdef : Check.iceVal Γ.target Γ.prog e = some v') (hc : constEval s e = some v) : v = v' := by
  simp only [constEval] at hc
  split at hc
  · rename_i w hw; simp at hc; subst hc
    exact (evalIntConstN_iceVal Γ s hs ht _ e v' (Nat.lt_succ_self _) hwt hdef _ false w false hw).1
  · simp at hc

/-- **Constant folding** (PLAN.md, *Proofs*). For a well-typed integer
constant expression `e` whose evaluation is defined (the specification
`Check.iceVal` gives it a value), `constEval s e = some v` implies that the
interpreter evaluates `e` to `v` in any state for the same program and
target, whatever its memory, objects, frame and access log, given
`SizeOf.sizeOf e` steps. The elaborator's state agrees with the program
on the target and the enumerations (`Agrees`), the target's integer types
have at least one byte (`WidthsOK`). -/
theorem constFold (Γ : Check.Env) (s : Elab.State) (hs : Agrees Γ s) (ht : WidthsOK Γ.target)
    (e : Expr) (v : Int) (hwt : Check.ExprWT Γ e)
    (hdef : (Check.iceVal Γ.target Γ.prog e).isSome) (hc : constEval s e = some v)
    (st : IState) (hp : st.ctx.prog = Γ.prog) (htg : st.ctx.target = Γ.target)
    (hf : SizeOf.sizeOf e ≤ st.fuel) :
    ∃ c ≤ SizeOf.sizeOf e, evalRV e st = .ok (.int v) { st with fuel := st.fuel - c } := by
  obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp hdef
  obtain rfl := constEval_iceVal Γ s hs ht e v v' hwt hv' hc
  exact evalRV_iceVal Γ ht e v hwt hv' st hp htg hf

/-- `1 || (0, 0)` is an integer constant expression whose evaluation is
defined (the comma is not evaluated, C11 6.6p3), so `constFold` covers it. -/
theorem iceVal_logOr_comma (t : Target) (p : Program) (T : QualType) (hT : T.ty = .int .int)
    (c : ValueCat) (l : SrcPos) :
    Check.iceVal t p (.mk (.logOr (.mk (.intConst 1) T c l)
      (.mk (.comma (.mk (.intConst 0) T c l) (.mk (.intConst 0) T c l)) T c l)) T c l) = some 1 := by
  simp [Check.iceVal, Check.iceForm, Check.isIntegerTy, Check.intKindOf, hT]

end LeanCFrontend.Interp.ConstFold
