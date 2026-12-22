/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Interp.Eval
import LeanCFrontend.Check.WellTyped
import LeanCFrontend.Elab.ConstEval

/-!
# The interpreter's operators on integer constants

One lemma per operator of integer constant expressions (C11 6.6p6): the
interpreter's checked arithmetic (`arith`, `unaryOp`, `compare`), truth
values (`truthOf`) and conversions (`convert`), on the values the
specification of integer constant expressions (`Check.iceVal`, with
`Check.evalArith`, `Check.evalUnary`, `Check.evalCmp`, `Check.convertInt`,
`Check.floatToInt`) gives a value, compute that value without changing the
state. Where the specification says the behaviour is undefined (`none`),
nothing is claimed: the interpreter reports the undefined behaviour (or, for
operands out of range, which well-typed expressions do not have, computes
something).

The operands are in the range of the operator's arithmetic (`InRange`), as
the values of well-typed operands are (`ConstFoldProof.lean`).
-/

namespace LeanCFrontend.Interp.ConstFold

open LeanCFrontend.Ast

/-! ## The monad -/

theorem bind_apply {α β : Type} (x : M α) (f : α → M β) (s : IState) :
    (x >>= f) s = match x s with | .ok a s' => f a s' | .error e s' => .error e s' := by
  show EStateM.bind x f s = _; unfold EStateM.bind; cases x s <;> rfl

theorem pure_apply {α : Type} (a : α) (s : IState) : (pure a : M α) s = .ok a s := rfl

theorem get_apply (s : IState) : (get : M IState) s = .ok s s := rfl

theorem tick_ok (s : IState) (h : s.fuel ≠ 0) :
    (tick : M Unit) s = .ok () { s with fuel := s.fuel - 1 } := by
  simp [tick, bind_apply, get_apply, h]; rfl

/-! ## Ranges and representations -/

/-- `a` is a value of the integer arithmetic `k`: two's complement or
unsigned at its width. -/
def InRange : ArithKind → Int → Prop
  | .signed w, a => -(2 ^ (w - 1) : Int) ≤ a ∧ a < 2 ^ (w - 1)
  | .unsigned w, a => 0 ≤ a ∧ a < 2 ^ w
  | _, _ => False

theorem toBits_eq (w : Nat) (v : Int) : toBits w v = Check.toBits w v := by
  simp [toBits, Check.toBits, Int.natCast_pow]

theorem toBits_cast (w : Nat) (v : Int) : (toBits w v : Int) = v % 2 ^ w := by
  have : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
  simp only [toBits, Int.natCast_pow, Int.cast_ofNat_Int]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem toBits_lt (w : Nat) (v : Int) : toBits w v < 2 ^ w := by
  have : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
  have h1 := toBits_cast w v
  have h2 := Int.emod_lt_of_pos v this
  have : ((toBits w v : Nat) : Int) < ((2 ^ w : Nat) : Int) := by
    rw [h1, Int.natCast_pow]; exact h2
  exact Int.ofNat_lt.mp this

theorem ofBitsSigned_eq (w : Nat) (hw : 0 < w) (n : Nat) :
    ofBitsSigned w n = Check.ofBitsSigned w n := by
  simp [ofBitsSigned, Check.ofBitsSigned, hw, Int.natCast_pow]

/-- Two's-complement reduction and back is the identity on values of the
width. -/
theorem ofBitsSigned_toBits (w : Nat) (hw : 0 < w) (v : Int)
    (h : -(2 ^ (w - 1) : Int) ≤ v ∧ v < 2 ^ (w - 1)) : ofBitsSigned w (toBits w v) = v := by
  have hp : (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by
    rw [← Int.pow_succ']; congr 1; omega
  have hq : (0 : Int) < 2 ^ (w - 1) := Int.pow_pos (by decide)
  have hc := toBits_cast w v
  have hpn : ((2 ^ (w - 1) : Nat) : Int) = 2 ^ (w - 1) := by simp [Int.natCast_pow]
  simp only [ofBitsSigned, hw, decide_true, Bool.true_and]
  by_cases hv : 0 ≤ v
  · have : v % 2 ^ w = v := Int.emod_eq_of_lt hv (by omega)
    rw [this] at hc
    have : ¬ toBits w v ≥ 2 ^ (w - 1) := by
      intro h'; have := Int.ofNat_le.mpr h'; rw [hpn] at this; omega
    simp [this, hc]
  · have : v % 2 ^ w = v + 2 ^ w := by
      rw [← Int.add_emod_right v (2 ^ w)]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [this] at hc
    have : toBits w v ≥ 2 ^ (w - 1) := by
      apply Int.ofNat_le.mp; rw [hpn, hc]; omega
    simp [this, hc, Int.natCast_pow]

/-! ## Arithmetic -/

theorem tdiv_neg_one (a : Int) : a.tdiv (-1) = -a := by
  rw [Int.tdiv_neg, Int.tdiv_one]

/-- `|a tmod b| < |b|`, with the sign of `a`. -/
theorem tmod_bounds (a b : Int) (hb : b ≠ 0) :
    (0 ≤ a → 0 ≤ a.tmod b ∧ a.tmod b < b.natAbs) ∧
    (a < 0 → -(b.natAbs : Int) < a.tmod b ∧ a.tmod b ≤ 0) := by
  have hpos : (0 : Int) < b.natAbs := by omega
  have key : ∀ x : Int, 0 ≤ x → 0 ≤ x.tmod b ∧ x.tmod b < b.natAbs := by
    intro x hx
    refine ⟨Int.tmod_nonneg _ hx, ?_⟩
    rcases Int.natAbs_eq b with h | h
    · rw [Int.tmod_eq_emod_of_nonneg hx]
      have := Int.emod_lt_of_pos x hpos
      rwa [show x % b = x % (b.natAbs : Int) by rw [← h]]
    · rw [h, Int.tmod_neg, Int.tmod_eq_emod_of_nonneg hx, Int.natAbs_neg, Int.natAbs_natCast]
      exact Int.emod_lt_of_pos x hpos
  refine ⟨key a, fun ha => ?_⟩
  have := key (-a) (by omega)
  rw [Int.neg_tmod] at this
  omega

theorem op_beq_self (op : ArithOp) : (op == op) = true := by cases op <;> rfl
theorem op_beq_div_rem : (ArithOp.rem == ArithOp.div) = false := rfl
theorem op_beq_shl_shr : (ArithOp.shr == ArithOp.shl) = false := rfl

/-- `arith` in two's-complement arithmetic, on values in range, where the
specification gives a value: the value, and no undefined behaviour. -/
theorem arith_signed (op : ArithOp) (w : Nat) (a b r : Int) (loc : SrcPos) (s : IState)
    (hw : 0 < w) (ha : InRange (.signed w) a) (hb : InRange (.signed w) b)
    (h : Check.evalArith (.signed w) op a b = some r) :
    arith op (.signed w) (.int a) (.int b) loc s = .ok (.int r) s := by
    have hq : (0 : Int) < 2 ^ (w - 1) := Int.pow_pos (by decide)
    simp only [InRange] at ha hb
    cases op <;> simp only [Check.evalArith] at h <;>
      simp [arith, bind_apply, pure_apply, forceInt, op_beq_self, op_beq_div_rem, op_beq_shl_shr]
    case add | sub | mul =>
      split at h <;> simp at h
      obtain rfl := h
      split
      · exfalso; omega
      · rfl
    case div =>
      split at h; · simp at h
      split at h <;> simp at h
      obtain rfl := h
      have : ¬ (a = -2 ^ (w - 1) ∧ b = -1) := by
        rintro ⟨rfl, rfl⟩; rw [tdiv_neg_one] at *; omega
      simp [*]
      split
      · exfalso; omega
      · rfl
    case rem =>
      split at h; · simp at h
      have hb0 : b ≠ 0 := by assumption
      split at h <;> simp at h
      obtain rfl := h
      have : ¬ (a = -2 ^ (w - 1) ∧ b = -1) := by
        rintro ⟨rfl, rfl⟩; rw [tdiv_neg_one] at *; omega
      have hbd := tmod_bounds a b hb0
      simp [*]
      split
      · exfalso; omega
      · rfl
    case shl =>
      split at h <;> simp at h
      rename_i hc
      obtain ⟨hr, rfl⟩ := h
      simp [show ¬ (b < 0 ∨ (w : Int) ≤ b) by omega, show ¬ (a < 0) by omega]
      split
      · exfalso; omega
      · rfl
    case shr =>
      split at h <;> simp at h
      rename_i hc
      obtain rfl := h
      simp [show ¬ (b < 0 ∨ (w : Int) ≤ b) by omega]
      have : (0 : Int) ≤ 2 ^ b.toNat := Int.pow_nonneg (by decide)
      rw [Int.fdiv_eq_ediv]; simp only [this, true_or, ↓reduceIte, Int.sub_zero]; rfl
    case bitAnd | bitOr | bitXor =>
      simp at h; rw [← h, ofBitsSigned_eq w hw, toBits_eq, toBits_eq]

/-- `arith` in unsigned arithmetic, on values in range, where the
specification gives a value. -/
theorem arith_unsigned (op : ArithOp) (w : Nat) (a b r : Int) (loc : SrcPos) (s : IState)
    (ha : InRange (.unsigned w) a) (hb : InRange (.unsigned w) b)
    (h : Check.evalArith (.unsigned w) op a b = some r) :
    arith op (.unsigned w) (.int a) (.int b) loc s = .ok (.int r) s := by
    have hm : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
    simp only [InRange] at ha hb
    cases op <;> simp only [Check.evalArith] at h <;>
      simp [arith, bind_apply, pure_apply, forceInt, op_beq_self, op_beq_div_rem, op_beq_shl_shr]
    case add | sub | mul =>
      simp at h; rw [← h, toBits_cast]
    case div =>
      split at h <;> simp at h
      rename_i hb0
      obtain rfl := h
      simp only [hb0, ↓reduceIte, Int.tdiv_eq_ediv_of_nonneg ha.1]
      show EStateM.Result.ok _ s = _
      rw [toBits_cast]
      have := Int.ediv_le_self b ha.1
      have := Int.ediv_nonneg ha.1 hb.1
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
    case rem =>
      split at h <;> simp at h
      rename_i hb0
      obtain rfl := h
      simp only [hb0, ↓reduceIte, Int.tmod_eq_emod_of_nonneg ha.1]
      show EStateM.Result.ok _ s = _
      rw [toBits_cast]
      have := Int.emod_nonneg a hb0
      have := Int.emod_lt_of_pos a (show 0 < b by omega)
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
    case shl =>
      split at h <;> simp at h
      rename_i hc
      obtain rfl := h
      simp only [show ¬ (b < 0 ∨ (w : Int) ≤ b) by omega, ↓reduceIte]
      show EStateM.Result.ok _ s = _
      rw [toBits_cast]
    case shr =>
      split at h <;> simp at h
      rename_i hc
      obtain rfl := h
      simp only [show ¬ (b < 0 ∨ (w : Int) ≤ b) by omega, ↓reduceIte]
      have : (0 : Int) ≤ 2 ^ b.toNat := Int.pow_nonneg (by decide)
      rw [Int.fdiv_eq_ediv]; simp only [this, true_or, ↓reduceIte, Int.sub_zero]; rfl
    case bitAnd | bitOr | bitXor =>
      simp at h; rw [← h, toBits_eq, toBits_eq]

/-! ## Unary operators, comparisons, truth values -/

/-- `unaryOp` on a value in range, where the specification gives a value. -/
theorem unaryOp_of_evalUnary (op : UnaryArith) (k : ArithKind) (v r : Int) (loc : SrcPos)
    (s : IState) (hw : ∀ w, k = .signed w → 0 < w) (hv : InRange k v)
    (h : Check.evalUnary k op v = some r) :
    unaryOp op k (.int v) loc s = .ok (.int r) s := by
  cases k <;> cases op <;> simp only [Check.evalUnary] at h <;> simp [InRange] at hv
  case signed.neg w =>
    have hw := hw w rfl
    simp only [unaryOp]
    have hq : (0 : Int) < 2 ^ (w - 1) := Int.pow_pos (by decide)
    apply arith_signed _ w 0 v r loc s hw (by simp only [InRange]; omega) (by simpa [InRange] using hv)
    simp [Check.evalArith]; split at h <;> simp_all
  case signed.bitNot w =>
    have hw := hw w rfl
    simp at h; subst h
    simp [unaryOp, bind_apply, pure_apply, forceInt]
    exact ofBitsSigned_toBits w hw _ (by omega)
  case unsigned.neg w =>
    simp only [unaryOp]
    have hm : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
    apply arith_unsigned _ w 0 v r loc s (by simp only [InRange]; omega) (by simpa [InRange] using hv)
    simp [Check.evalArith]; simpa using h
  case unsigned.bitNot w =>
    simp at h; subst h
    have hm : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
    simp [unaryOp, bind_apply, pure_apply, forceInt, toBits_cast]
    rw [← Int.add_emod_right (-v - 1) (2 ^ w),
      Int.emod_eq_of_lt (a := -v - 1 + 2 ^ w) (b := 2 ^ w) (by omega) (by omega)]
    omega

theorem int_compare_cases (a b : Int) :
    (a < b ∧ Ord.compare a b = .lt) ∨ (a = b ∧ Ord.compare a b = .eq) ∨
      (b < a ∧ Ord.compare a b = .gt) := by
  rcases Int.lt_trichotomy a b with h | h | h
  · exact .inl ⟨h, Int.compare_eq_lt.mpr h⟩
  · exact .inr (.inl ⟨h, Int.compare_eq_eq.mpr h⟩)
  · exact .inr (.inr ⟨h, Int.compare_eq_gt.mpr h⟩)
theorem cmpResult_eq (op : CmpOp) (a b : Int) : cmpResult op (Ord.compare a b) = Check.evalCmp op a b := by
  rcases int_compare_cases a b with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h'] <;> cases op <;>
    simp [cmpResult, Check.evalCmp, bne] <;> omega

theorem compare_of_evalCmp (op : CmpOp) (k : CmpKind) (a b : Int) (loc : SrcPos) (s : IState)
    (hk : (∃ w, k = .signed w) ∨ (∃ w, k = .unsigned w)) :
    Interp.compare op k (.int a) (.int b) loc s = .ok (Check.evalCmp op a b) s := by
  rcases hk with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;>
    simp [Interp.compare, bind_apply, pure_apply, forceInt, cmpResult_eq]

/-! ## Conversions -/

theorem two_pow_cast (n : Nat) : (((2 ^ n : Nat)) : Int) = 2 ^ n := by norm_cast

theorem wrapKind_eq (t : Target) (k : IntKind) (v : Int) (hw : 0 < t.intWidth k) :
    wrapKind t k v = Check.convertInt t k v := by
  unfold wrapKind Check.convertInt
  by_cases hb : k = .bool
  · subst hb; simp [show (IntKind.bool == IntKind.bool) = true from rfl]
  · have hb' : (k == .bool) = false := by cases k <;> simp_all <;> rfl
    simp only [hb', hb, Bool.false_eq_true, ↓reduceIte]
    have hc := toBits_cast (t.intWidth k) v
    have hm : (0 : Int) < 2 ^ t.intWidth k := Int.pow_pos (by decide)
    have hr := Int.emod_nonneg v (show (2 : Int) ^ t.intWidth k ≠ 0 by omega)
    have hr' := Int.emod_lt_of_pos v hm
    have hp : (2 : Int) ^ t.intWidth k = 2 * 2 ^ (t.intWidth k - 1) := by
      rw [← Int.pow_succ']; congr 1; omega
    simp only [Check.maxVal, hb, ↓reduceIte]
    cases hs : t.isSigned k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hc]; split <;> omega
    · simp only [↓reduceIte]
      generalize hW : t.intWidth k = w at *
      unfold ofBitsSigned
      by_cases h : toBits w v ≥ 2 ^ (w - 1)
      · have h' : v % 2 ^ w > 2 ^ (w - 1) - 1 := by
          have := Int.ofNat_le.mpr h; rw [two_pow_cast, hc] at this; omega
        simp only [hw, decide_true, h, Bool.and_self, ↓reduceIte, h', hc, two_pow_cast]
      · have h' : ¬ v % 2 ^ w > 2 ^ (w - 1) - 1 := by
          intro h''; apply h; apply Int.ofNat_le.mp; rw [two_pow_cast, hc]; omega
        simp [h, h', hc]

theorem intKindOf_eq (p : Program) (ty : CType) (k : IntKind) (h : Check.intKindOf p ty = some k) :
    intKindOf? p ty = some k := by
  cases ty <;> simp_all [Check.intKindOf, intKindOf?]
  obtain ⟨a, h1, h2⟩ := h; simp [h1, h2]

theorem truthOf_int (ty : CType) (v : Int) (loc : SrcPos) (s : IState) :
    truthOf ty (.int v) loc s = .ok (v != 0) s := by
  simp [truthOf, truthy, pure_apply]

/-- The truth value of an integer changes nothing else (`truthOfE`). -/
theorem truthOfE_int (ty : CType) (v : Int) (loc : SrcPos) (s : IState) :
    truthOfE ty (.int v) loc s = .ok (v != 0) s := by
  simp [truthOfE, truthOf, truthy, bind_apply, pure_apply]

theorem convert_int (src dst : CType) (k : IntKind) (v : Int) (loc : SrcPos) (s : IState)
    (hk : Check.intKindOf s.ctx.prog dst = some k) (hw : 0 < s.ctx.target.intWidth k) :
    convert src dst (.int v) loc s = .ok (.int (Check.convertInt s.ctx.target k v)) s := by
  have hk' := intKindOf_eq _ _ _ hk
  have hm : (Value.int v == Value.missing) = false := rfl
  cases dst <;> simp [Check.intKindOf] at hk
  all_goals
    simp only [convert, bind_apply, get_apply, hm, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hk']
  all_goals
    by_cases hb : k = .bool
    · subst hb
      simp [show (IntKind.bool == IntKind.bool) = true from rfl, bind_apply, truthOf_int, pure_apply,
        Check.convertInt]
    · have hb' : (k == IntKind.bool) = false := by cases k <;> simp_all <;> rfl
      simp only [hb', Bool.false_eq_true, ↓reduceIte, pure_apply, wrapKind_eq _ _ _ hw]

/-- The bounds of a kind other than `_Bool`, as the specification and the
target state them. -/
theorem intBounds_eq (t : Target) (k : IntKind) (hb : k ≠ .bool) :
    Check.minVal t k = t.intMin k ∧ Check.maxVal t k = (t.intMax k : Int) := by
  simp only [Check.minVal, Check.maxVal, Target.intMin, Target.intMax, hb, ↓reduceIte]
  have hp : (1 : Nat) ≤ 2 ^ (t.intWidth k - 1) := Nat.one_le_two_pow
  have hq : (1 : Nat) ≤ 2 ^ t.intWidth k := Nat.one_le_two_pow
  by_cases hs : t.isSigned k = true
  · simp only [hs, ↓reduceIte]; rw [Int.ofNat_sub hp]; simp
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]; rw [Int.ofNat_sub hq]; simp

theorem floatToInt_supported {t : Target} {fk : FloatKind} {k : IntKind} {v : FloatBits}
    {r : Int} (h : Check.floatToInt t fk k v = some r) : t.floatSupported fk = true := by
  cases hs : t.floatSupported fk <;> simp_all [Check.floatToInt]

/-- A floating constant converted to `_Bool`: 0 for a zero, else 1. -/
theorem floatToInt_bool (t : Target) (fk : FloatKind) (hfk : t.floatSupported fk = true) (v : FloatBits) :
    Check.floatToInt t fk .bool v = some (if v.isZero then 0 else 1) := by
  simp [Check.floatToInt, hfk]

/-- A floating constant converted to an integer kind other than `_Bool`:
the truncation, in the kind's range. -/
theorem floatToInt_int (t : Target) (fk : FloatKind) (hfk : t.floatSupported fk = true) (k : IntKind)
    (hk : k ≠ .bool) (v : FloatBits) :
    Check.floatToInt t fk k v = v.toInt? (t.intMin k) (t.intMax k) := by
  obtain ⟨h1, h2⟩ := intBounds_eq t k hk
  simp [Check.floatToInt, hfk, hk, h1, h2]

theorem convert_float (fk : FloatKind) (dst : CType) (k : IntKind) (b : FloatBits) (r : Int)
    (loc : SrcPos) (s : IState) (hk : Check.intKindOf s.ctx.prog dst = some k)
    (h : Check.floatToInt s.ctx.target fk k b = some r) :
    convert (.float fk) dst (.float b false) loc s = .ok (.int r) s := by
  have hk' := intKindOf_eq _ _ _ hk
  have hm : (Value.float b false == Value.missing) = false := rfl
  have hfk := floatToInt_supported h
  cases dst <;> simp [Check.intKindOf] at hk
  all_goals
    simp only [convert, bind_apply, get_apply, hm, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hk']
  all_goals
    by_cases hb : k = .bool
    · subst hb
      rw [floatToInt_bool _ _ hfk] at h
      simp [show (IntKind.bool == IntKind.bool) = true from rfl, bind_apply, truthOf, pure_apply]
      split <;> simp_all
    · have hb' : (k == IntKind.bool) = false := by cases k <;> simp_all <;> rfl
      rw [floatToInt_int _ _ hfk _ hb] at h
      simp only [hb', Bool.false_eq_true, ↓reduceIte, h, bind_apply, dropSign_float_false,
        pure_apply]
  all_goals done


/-! ## The elaborator's operators

Where the specification gives a value, the elaborator's folding
(`normArith`, `foldIntArith`, `bitwise`, `wrapTo`, `fitsIn`, the casts of
floating constants) gives the same value and leaves the overflow flag as it
was, from operands in the range of the arithmetic. Where the specification
says the behaviour is undefined the elaborator reports an overflow or an
error (for `INT_MIN % -1`, `foldIntArith_rem_min_neg_one`).
-/

section Elab
open LeanCFrontend.Elab

/-- A value in the range of a signed arithmetic is its own normal form. -/
theorem normArith_signed_ok (w : Nat) (v : Int) (f : Bool)
    (h : -(2 ^ (w - 1) : Int) ≤ v ∧ v < 2 ^ (w - 1)) :
    (normArith (.signed w) v).run f = .ok (v, f) := by
  simp only [normArith, StateT.run, two_pow_cast]
  rw [ite_eq_right_iff.mpr (by intro h'; simp at h'; omega)]; rfl

/-- Unsigned arithmetic reduces modulo `2 ^ w`. -/
theorem normArith_unsigned_ok (w : Nat) (v : Int) (f : Bool) :
    (normArith (.unsigned w) v).run f = .ok (v % 2 ^ w, f) := by
  have : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
  have := Int.emod_nonneg v (show (2:Int) ^ w ≠ 0 by omega)
  simp [normArith, StateT.run, pure, StateT.pure, Except.pure, show ¬ (v % 2 ^ w < 0) by omega]

@[simp] theorem except_error_bind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = Except.error e := rfl
@[simp] theorem except_ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

/-- The representation `bitwise` takes of a value of the width. -/
theorem bitsOf_eq (w : Nat) (v : Int) (h : -(2 ^ w : Int) ≤ v ∧ v < 2 ^ w) :
    (if v < 0 then v + ((2 ^ w : Nat) : Int) else v).toNat = Check.toBits w v := by
  rw [two_pow_cast]
  simp only [Check.toBits]
  congr 1
  by_cases hv : v < 0
  · simp only [hv, ↓reduceIte]
    rw [← Int.add_emod_right v (2 ^ w)]
    exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
  · simp only [hv, ↓reduceIte]; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm

theorem bitwise_signed (w : Nat) (hw : 0 < w) (f : Nat → Nat → Nat) (a b : Int)
    (ha : -(2 ^ (w - 1) : Int) ≤ a ∧ a < 2 ^ (w - 1)) (hb : -(2 ^ (w - 1) : Int) ≤ b ∧ b < 2 ^ (w - 1)) :
    bitwise (.signed w) w f a b = Check.ofBitsSigned w (f (Check.toBits w a) (Check.toBits w b)) := by
  have hp : (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by rw [← Int.pow_succ']; congr 1; omega
  have hq : (0 : Int) < 2 ^ (w - 1) := Int.pow_pos (by decide)
  simp only [bitwise]
  rw [bitsOf_eq w a (by omega), bitsOf_eq w b (by omega)]
  simp only [Check.ofBitsSigned, two_pow_cast]
  by_cases h : f (Check.toBits w a) (Check.toBits w b) ≥ 2 ^ (w - 1)
  · have := Int.ofNat_le.mpr h; rw [two_pow_cast] at this
    simp [h, this]
  · have : ¬ (2 ^ (w - 1) : Int) ≤ ((f (Check.toBits w a) (Check.toBits w b) : Nat) : Int) := by
      intro h'; apply h; apply Int.ofNat_le.mp; rw [two_pow_cast]; exact h'
    simp [h, this]

theorem bitwise_unsigned (w : Nat) (f : Nat → Nat → Nat) (a b : Int)
    (ha : 0 ≤ a ∧ a < 2 ^ w) (hb : 0 ≤ b ∧ b < 2 ^ w) :
    bitwise (.unsigned w) w f a b = (f (Check.toBits w a) (Check.toBits w b) : Nat) := by
  simp only [bitwise]
  rw [bitsOf_eq w a (by omega), bitsOf_eq w b (by omega)]

/-- A signed binary operator whose result the specification defines.
The right operand of a shift need not be in the range of the arithmetic. -/
theorem foldIntArith_signed_ok (pos : SrcPos) (op : ArithOp) (w : Nat) (a b v : Int) (f : Bool)
    (hw : 0 < w) (ha : InRange (.signed w) a) (hb : op.isShift = false → InRange (.signed w) b)
    (h : Check.evalArith (.signed w) op a b = some v) :
    (foldIntArith pos op (.signed w) a b).run f = .ok (v, f) := by
  simp only [InRange] at ha hb
  have hq : (0 : Int) < 2 ^ (w - 1) := Int.pow_pos (by decide)
  cases op <;> simp [Check.evalArith] at h <;>
    simp only [foldIntArith, ArithKind.width?, StateT.run, bind]
  case add | sub | mul =>
    obtain ⟨hr, rfl⟩ := h; exact normArith_signed_ok w _ f hr
  case div =>
    obtain ⟨hb0, hr, rfl⟩ := h
    simp only [hb0, beq_iff_eq, ↓reduceIte]
    exact normArith_signed_ok w _ f hr
  case rem =>
    have hb := hb rfl
    obtain ⟨hb0, hr, rfl⟩ := h
    have hx : ¬ (b = -1 ∧ a = -2 ^ (w - 1)) := by
      rintro ⟨rfl, rfl⟩; rw [Int.tdiv_neg, Int.tdiv_one] at hr; omega
    simp only [hb0, beq_iff_eq, ↓reduceIte, Bool.true_and, Bool.and_eq_true,
      two_pow_cast, hx]
    have ht := tmod_bounds a b hb0
    have hnb : (b.natAbs : Int) ≤ 2 ^ (w - 1) := by omega
    refine normArith_signed_ok w _ f ?_
    by_cases h0 : 0 ≤ a
    · have := ht.1 h0; omega
    · have := ht.2 (by omega); omega
  case shl =>
    obtain ⟨⟨hb0, hbw, ha0⟩, hr, rfl⟩ := h
    simp only [show ¬ b < 0 by omega, show ¬ b ≥ (w : Int) by omega, show ¬ a < 0 by omega, decide_false,
      Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact normArith_signed_ok w _ f hr
  case shr =>
    obtain ⟨⟨hb0, hbw⟩, rfl⟩ := h
    simp only [show ¬ b < 0 by omega, show ¬ b ≥ (w : Int) by omega, decide_false,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte, show (ArithOp.shr == ArithOp.shl) = false from rfl]
    have : (0 : Int) ≤ 2 ^ b.toNat := Int.pow_nonneg (by decide)
    simp [pure, StateT.pure, Except.pure, Int.fdiv_eq_ediv, this]
  case bitAnd | bitOr | bitXor =>
    subst h; simp [pure, StateT.pure, Except.pure, bitwise_signed w hw _ a b ha (hb rfl)]

/-- An unsigned binary operator whose result the specification defines. -/
theorem foldIntArith_unsigned_ok (pos : SrcPos) (op : ArithOp) (w : Nat) (a b v : Int) (f : Bool)
    (ha : InRange (.unsigned w) a) (hb : op.isShift = false → InRange (.unsigned w) b)
    (h : Check.evalArith (.unsigned w) op a b = some v) :
    (foldIntArith pos op (.unsigned w) a b).run f = .ok (v, f) := by
  simp only [InRange] at ha hb
  have hm : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
  cases op <;> simp [Check.evalArith] at h <;>
    simp only [foldIntArith, ArithKind.width?, StateT.run, bind]
  case add | sub | mul => subst h; exact normArith_unsigned_ok w _ f
  case div =>
    have hb := hb rfl
    obtain ⟨hb0, rfl⟩ := h
    simp only [hb0, beq_iff_eq, ↓reduceIte]
    have := normArith_unsigned_ok w (a.tdiv b) f; simp only [StateT.run] at this; rw [this]
    rw [Int.tdiv_eq_ediv_of_nonneg ha.1]
    have h1 := Int.ediv_nonneg ha.1 hb.1
    have h2 := Int.ediv_le_self b ha.1
    rw [Int.emod_eq_of_lt h1 (by omega)]
  case rem =>
    have hb := hb rfl
    obtain ⟨hb0, rfl⟩ := h
    simp only [hb0, beq_iff_eq, ↓reduceIte, Bool.false_and, Bool.false_eq_true]
    have := normArith_unsigned_ok w (a.tmod b) f; simp only [StateT.run] at this; rw [this]
    rw [Int.tmod_eq_emod_of_nonneg ha.1]
    have h1 := Int.emod_nonneg a (show b ≠ 0 from hb0)
    have h2 := Int.emod_lt_of_pos a (show 0 < b by omega)
    rw [Int.emod_eq_of_lt h1 (by omega)]
  case shl =>
    obtain ⟨⟨hb0, hbw⟩, rfl⟩ := h
    simp only [show ¬ b < 0 by omega, show ¬ b ≥ (w : Int) by omega, decide_false,
      Bool.false_or, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact normArith_unsigned_ok w _ f
  case shr =>
    obtain ⟨⟨hb0, hbw⟩, rfl⟩ := h
    simp only [show ¬ b < 0 by omega, show ¬ b ≥ (w : Int) by omega, decide_false,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte, show (ArithOp.shr == ArithOp.shl) = false from rfl]
    have : (0 : Int) ≤ 2 ^ b.toNat := Int.pow_nonneg (by decide)
    simp [pure, StateT.pure, Except.pure, Int.fdiv_eq_ediv, this]
  case bitAnd | bitOr | bitXor =>
    subst h; simp [pure, StateT.pure, Except.pure, bitwise_unsigned w _ a b ha (hb rfl)]

/-! Conversions -/

theorem kind_beq_bool (k : IntKind) : (k == IntKind.bool) = decide (k = .bool) := by
  cases k <;> rfl

theorem wrapTo_eq (t : Target) (k : IntKind) (v : Int) :
    wrapTo t k v = Check.convertInt t k v := by
  simp only [wrapTo, Target.wrapInt, Check.convertInt, kind_beq_bool]
  by_cases hb : k = .bool
  · subst hb; by_cases hv : v = 0 <;> simp [hv]
  · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte, two_pow_cast]
    have hm : (0 : Int) < 2 ^ t.intWidth k := Int.pow_pos (by decide)
    have h0 := Int.emod_nonneg v (show (2:Int) ^ t.intWidth k ≠ 0 by omega)
    have h1 := Int.emod_lt_of_pos v hm
    simp only [show ¬ (v % 2 ^ t.intWidth k < 0) by omega, ↓reduceIte, Check.maxVal, hb, Target.intMax]
    cases hs : t.isSigned k
    · simp; omega
    · simp only [↓reduceIte]
      have hp : (1 : Nat) ≤ 2 ^ (t.intWidth k - 1) := Nat.one_le_two_pow
      rw [Int.ofNat_sub hp]; simp

theorem fitsIn_iff (t : Target) (k : IntKind) (hb : k ≠ .bool) (v : Int) :
    fitsIn t k v = true ↔ Check.Representable t k v := by
  simp only [fitsIn, Check.Representable, Check.minVal, Check.maxVal, Target.intMin, Target.intMax, hb,
    ↓reduceIte, Bool.and_eq_true]
  have hp : (1 : Nat) ≤ 2 ^ (t.intWidth k - 1) := Nat.one_le_two_pow
  have hq : (1 : Nat) ≤ 2 ^ t.intWidth k := Nat.one_le_two_pow
  by_cases hs : t.isSigned k = true
  · simp only [hs, ↓reduceIte]; rw [Int.ofNat_sub hp]; simp
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]; rw [Int.ofNat_sub hq]; simp

/-! Unary operators -/

/-- Unary `-` and `~` where the specification defines the result. -/
theorem unary_ok (k : ArithKind) (op : UnaryArith) (v r : Int) (f : Bool) (hv : InRange k v)
    (h : Check.evalUnary k op v = some r) :
    (match op with
      | .neg => normArith k (-v)
      | .bitNot => normArith k (-v - 1) : CEval Int).run f = .ok (r, f) := by
  cases k with
  | signed w =>
    simp only [InRange] at hv
    cases op <;> simp [Check.evalUnary] at h
    · obtain ⟨hr, rfl⟩ := h; exact normArith_signed_ok w _ f (by omega)
    · subst h; exact normArith_signed_ok w _ f (by omega)
  | unsigned w =>
    simp only [InRange] at hv
    cases op <;> simp [Check.evalUnary] at h
    · subst h; exact normArith_unsigned_ok w _ f
    · subst h; simp only [normArith_unsigned_ok]
      rw [show -v - 1 = (2 ^ w - 1 - v) + (-1) * 2 ^ w by omega, Int.add_mul_emod_self_right]
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
  | _ => cases op <;> simp [Check.evalUnary] at h

/-- The elaborator reports `INT_MIN % -1` as an overflow, as GCC does:
its behaviour is undefined (C11 6.5.5p6), and the checker's `evalArith`
gives `none`. -/
theorem foldIntArith_rem_min_neg_one :
    (foldIntArith default .rem (.signed 32) (-2 ^ 31) (-1)).run false = .ok (0, true) ∧
    Check.evalArith (.signed 32) .rem (-2 ^ 31) (-1) = none := by
  exact ⟨rfl, by decide⟩

end Elab

end LeanCFrontend.Interp.ConstFold
