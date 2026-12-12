/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Elab.Literals

/-!
# The type of an integer constant (C11 6.4.4.1)

PLAN.md (*Proofs: Integer constant typing*): the type chosen for an integer
literal matches the table of C11 6.4.4.1p5, stated as a list of candidate
types per suffix and base.

The first part restates the table, one theorem per row: the suffix (none,
`u`, `l`, `ul`, `ll`, `ull`, with `u` in either position and either case)
and whether the constant is decimal or not. Octal, hexadecimal and binary
constants (binary is C23 and a GNU extension) share the non-decimal column.
The C23 table (C23 6.4.4.1p6) is the same for these suffixes.

The second part specifies `intConstType`: the type is the first candidate
whose range contains the value (`intConstType_eq_ok_iff`); when there is
none, a decimal constant without `u` that fits `unsigned long long` is
`decimalUnsigned` (GCC gives it the type `__int128`, with a warning) and
anything else is `tooLarge`.
-/

namespace LeanCFrontend.Elab

open Syntax Ast

/-! ## The table of C11 6.4.4.1p5 -/

/-- C11 6.4.4.1p5, no suffix, decimal: `int`, `long int`, `long long int`. -/
theorem intCandidates_none_decimal (lit : IntLit) (hb : lit.base = .decimal)
    (hu : lit.unsigned = false) (hl : lit.long = .none) :
    intCandidates lit = [.int, .long, .llong] := by
  obtain ⟨v, b, u, l⟩ := lit
  simp only at hb hu hl
  subst hb hu hl
  rfl

/-- C11 6.4.4.1p5, no suffix, octal, hexadecimal or binary: `int`,
`unsigned int`, `long int`, `unsigned long int`, `long long int`,
`unsigned long long int`. -/
theorem intCandidates_none_nondecimal (lit : IntLit) (hb : lit.base ≠ .decimal)
    (hu : lit.unsigned = false) (hl : lit.long = .none) :
    intCandidates lit = [.int, .uint, .long, .ulong, .llong, .ullong] := by
  obtain ⟨v, b, u, l⟩ := lit
  simp only at hb hu hl
  subst hu hl
  cases b <;> first | exact absurd rfl hb | rfl

/-- C11 6.4.4.1p5, suffix `u` (any base): `unsigned int`,
`unsigned long int`, `unsigned long long int`. -/
theorem intCandidates_u (lit : IntLit) (hu : lit.unsigned = true) (hl : lit.long = .none) :
    intCandidates lit = [.uint, .ulong, .ullong] := by
  obtain ⟨v, b, u, l⟩ := lit
  simp only at hu hl
  subst hu hl
  rfl

/-- C11 6.4.4.1p5, suffix `l`, decimal: `long int`, `long long int`. -/
theorem intCandidates_l_decimal (lit : IntLit) (hb : lit.base = .decimal)
    (hu : lit.unsigned = false) (hl : lit.long = .long) :
    intCandidates lit = [.long, .llong] := by
  obtain ⟨v, b, u, l⟩ := lit
  simp only at hb hu hl
  subst hb hu hl
  rfl

/-- C11 6.4.4.1p5, suffix `l`, octal, hexadecimal or binary: `long int`,
`unsigned long int`, `long long int`, `unsigned long long int`. -/
theorem intCandidates_l_nondecimal (lit : IntLit) (hb : lit.base ≠ .decimal)
    (hu : lit.unsigned = false) (hl : lit.long = .long) :
    intCandidates lit = [.long, .ulong, .llong, .ullong] := by
  obtain ⟨v, b, u, l⟩ := lit
  simp only at hb hu hl
  subst hu hl
  cases b <;> first | exact absurd rfl hb | rfl

/-- C11 6.4.4.1p5, suffix `ul` (any base): `unsigned long int`,
`unsigned long long int`. -/
theorem intCandidates_ul (lit : IntLit) (hu : lit.unsigned = true) (hl : lit.long = .long) :
    intCandidates lit = [.ulong, .ullong] := by
  obtain ⟨v, b, u, l⟩ := lit
  simp only at hu hl
  subst hu hl
  rfl

/-- C11 6.4.4.1p5, suffix `ll`, decimal: `long long int`. -/
theorem intCandidates_ll_decimal (lit : IntLit) (hb : lit.base = .decimal)
    (hu : lit.unsigned = false) (hl : lit.long = .longLong) :
    intCandidates lit = [.llong] := by
  obtain ⟨v, b, u, l⟩ := lit
  simp only at hb hu hl
  subst hb hu hl
  rfl

/-- C11 6.4.4.1p5, suffix `ll`, octal, hexadecimal or binary:
`long long int`, `unsigned long long int`. -/
theorem intCandidates_ll_nondecimal (lit : IntLit) (hb : lit.base ≠ .decimal)
    (hu : lit.unsigned = false) (hl : lit.long = .longLong) :
    intCandidates lit = [.llong, .ullong] := by
  obtain ⟨v, b, u, l⟩ := lit
  simp only at hb hu hl
  subst hu hl
  cases b <;> first | exact absurd rfl hb | rfl

/-- C11 6.4.4.1p5, suffix `ull` (any base): `unsigned long long int`. -/
theorem intCandidates_ull (lit : IntLit) (hu : lit.unsigned = true) (hl : lit.long = .longLong) :
    intCandidates lit = [.ullong] := by
  obtain ⟨v, b, u, l⟩ := lit
  simp only at hu hl
  subst hu hl
  rfl

/-- `unsigned long long` is a candidate for every constant except a decimal
one without `u`. -/
theorem ullong_mem_intCandidates (lit : IntLit)
    (h : lit.base ≠ .decimal ∨ lit.unsigned = true) : IntKind.ullong ∈ intCandidates lit := by
  cases hu : lit.unsigned
  · have hb : lit.base ≠ .decimal := by simpa [hu] using h
    cases hl : lit.long
    · simp [intCandidates_none_nondecimal lit hb hu hl]
    · simp [intCandidates_l_nondecimal lit hb hu hl]
    · simp [intCandidates_ll_nondecimal lit hb hu hl]
  · cases hl : lit.long
    · simp [intCandidates_u lit hu hl]
    · simp [intCandidates_ul lit hu hl]
    · simp [intCandidates_ull lit hu hl]

/-! ## The chosen type -/

/-- The type of an integer constant is `k` exactly when `k` is a candidate
whose range contains the value and the range of every earlier candidate
does not (C11 6.4.4.1p5: "the first of the corresponding list in which its
value can be represented"). -/
theorem intConstType_eq_ok_iff (t : Target) (lit : IntLit) (k : IntKind) :
    intConstType t lit = .ok k ↔
      ∃ pre post, intCandidates lit = pre ++ k :: post ∧ lit.value ≤ t.intMax k ∧
        ∀ k' ∈ pre, t.intMax k' < lit.value := by
  have key : (intCandidates lit).find? (fun k => decide (lit.value ≤ t.intMax k)) = some k ↔
      ∃ pre post, intCandidates lit = pre ++ k :: post ∧ lit.value ≤ t.intMax k ∧
        ∀ k' ∈ pre, t.intMax k' < lit.value := by
    rw [List.find?_eq_some_iff_append]
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le]
    constructor
    · rintro ⟨h, pre, post, he, hp⟩; exact ⟨pre, post, he, h, hp⟩
    · rintro ⟨pre, post, he, h, hp⟩; exact ⟨h, pre, post, he, hp⟩
  rw [← key]
  unfold intConstType
  split
  · rename_i k' h
    rw [h]
    constructor
    · intro e; cases e; rfl
    · intro e; cases e; rfl
  · rename_i h
    rw [h]
    constructor
    · intro e; split at e <;> cases e
    · intro e; cases e

/-- The chosen type is a candidate whose range contains the value. -/
theorem intConstType_ok_mem (t : Target) (lit : IntLit) (k : IntKind)
    (h : intConstType t lit = .ok k) :
    k ∈ intCandidates lit ∧ lit.value ≤ t.intMax k := by
  obtain ⟨pre, post, he, hv, _⟩ := (intConstType_eq_ok_iff t lit k).mp h
  exact ⟨by rw [he]; simp, hv⟩

/-- The value fits no candidate exactly when the constant has no type. -/
theorem intConstType_none_iff (t : Target) (lit : IntLit) :
    (∀ k, intConstType t lit ≠ .ok k) ↔ ∀ k ∈ intCandidates lit, t.intMax k < lit.value := by
  unfold intConstType
  split
  · rename_i k h
    rw [List.find?_eq_some_iff_append] at h
    obtain ⟨hk, pre, post, he, _⟩ := h
    simp only [decide_eq_true_eq] at hk
    constructor
    · intro h; exact absurd rfl (h k)
    · intro h; have := h k (by rw [he]; simp); omega
  · rename_i h
    rw [List.find?_eq_none] at h
    simp only [decide_eq_true_eq, Nat.not_le] at h
    refine ⟨fun _ => h, fun _ k => ?_⟩
    split <;> intro e <;> cases e

/-- A constant is `decimalUnsigned` exactly when its value fits no
candidate but fits `unsigned long long`. -/
theorem intConstType_eq_decimalUnsigned_iff (t : Target) (lit : IntLit) :
    intConstType t lit = .decimalUnsigned ↔
      (∀ k ∈ intCandidates lit, t.intMax k < lit.value) ∧ lit.value ≤ t.intMax .ullong := by
  unfold intConstType
  split
  · rename_i k h
    rw [List.find?_eq_some_iff_append] at h
    obtain ⟨hk, pre, post, he, _⟩ := h
    simp only [decide_eq_true_eq] at hk
    constructor
    · intro e; cases e
    · intro ⟨h, _⟩; have := h k (by rw [he]; simp); omega
  · rename_i h
    rw [List.find?_eq_none] at h
    simp only [decide_eq_true_eq, Nat.not_le] at h
    split
    · rename_i hv; exact ⟨fun _ => ⟨h, hv⟩, fun _ => rfl⟩
    · rename_i hv; exact ⟨fun e => (by cases e), fun ⟨_, h'⟩ => absurd h' hv⟩

/-- Only a decimal constant without `u` can be `decimalUnsigned`: for every
other constant `unsigned long long` is a candidate. -/
theorem intConstType_decimalUnsigned_base (t : Target) (lit : IntLit)
    (h : intConstType t lit = .decimalUnsigned) :
    lit.base = .decimal ∧ lit.unsigned = false := by
  obtain ⟨hall, hv⟩ := (intConstType_eq_decimalUnsigned_iff t lit).mp h
  by_cases hb : lit.base = .decimal
  · refine ⟨hb, ?_⟩
    cases hu : lit.unsigned
    · rfl
    · have := hall _ (ullong_mem_intCandidates lit (.inr hu)); omega
  · have := hall _ (ullong_mem_intCandidates lit (.inl hb)); omega

/-- A constant is `tooLarge` exactly when its value fits no candidate and
does not fit `unsigned long long`. -/
theorem intConstType_eq_tooLarge_iff (t : Target) (lit : IntLit) :
    intConstType t lit = .tooLarge ↔
      (∀ k ∈ intCandidates lit, t.intMax k < lit.value) ∧ t.intMax .ullong < lit.value := by
  unfold intConstType
  split
  · rename_i k h
    rw [List.find?_eq_some_iff_append] at h
    obtain ⟨hk, pre, post, he, _⟩ := h
    simp only [decide_eq_true_eq] at hk
    constructor
    · intro e; cases e
    · intro ⟨h, _⟩; have := h k (by rw [he]; simp); omega
  · rename_i h
    rw [List.find?_eq_none] at h
    simp only [decide_eq_true_eq, Nat.not_le] at h
    split
    · rename_i hv; exact ⟨fun e => (by cases e), fun ⟨_, h'⟩ => absurd hv (by omega)⟩
    · rename_i hv; exact ⟨fun _ => ⟨h, by omega⟩, fun _ => rfl⟩

end LeanCFrontend.Elab
