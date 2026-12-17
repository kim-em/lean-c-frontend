/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Layout.Proofs

/-!
# The layout theorems of PLAN.md

The properties PLAN.md (*Proofs: Layout*) requires "for every composite the
layout function produces", stated over an arbitrary `c : CompositeSpec` and
the placements of `layout c`. They are assembled from the lemmas of
`LeanCFrontend.Layout.Proofs`.

Hypotheses are only ones the elaborator guarantees for every composite it
lays out (`Elab.Types`):

* `0 < natAlign`: every type's alignment is at least 1;
* `0 < explicitAlign` (`explicitAlign ≥ 1`) and `0 < alignAttr`: both
  default to 1, and `aligned`/`_Alignas` values are positive;
* a member is *packed* (`FieldSpec.isPacked`) when the composite is, or when
  it has a `packed` attribute of its own (`FieldSpec.packed`); the
  non-packed statements assume neither;
* `explicitAlign ∣ natAlign ∨ natAlign ∣ explicitAlign`: both are powers of
  two (`aligned` rejects other values, and every type alignment is one);
* a bit-field's width is at most the width `8 * size` of its declared type.

The theorems, by PLAN.md property:

* **Offsets are multiples of the alignment, unless packed.**
  Ordinary members: `layout_ordinary_aligned`; packed members:
  `layout_packed_aligned`; explicitly aligned members:
  `layout_explicit_aligned`, `layout_bitField_explicit_aligned`,
  `layout_bitField_explicit_aligned_packed`; bit-fields (which have no byte
  offset of their own) lie within one aligned unit of their declared type:
  `layout_bitField_in_unit`; a packed bit-field without explicit alignment
  starts where the previous member ends:
  `layout_bitField_packed_next`; and a bit-field that fits in the rest of
  the current unit shares it: `layout_bitField_adjacent`.
* **Struct members don't overlap; bit-fields sharing a unit have disjoint
  bit ranges:** `layout_struct_disjoint`. Union members all start at 0:
  `layout_union_start`.
* **Zero-width bit-fields start the next unit:** `layout_zeroWidth_aligned`,
  `layout_zeroWidth_unit_aligned`, `layout_zeroWidth_next_unit`,
  `layout_zeroWidth_next_unit_plain`, `layout_after_zeroWidth`; what they
  contribute to the alignment, per target ABI: `alignContribution_zeroWidth` (System V: nothing),
  `alignContribution_zeroWidth_aapcs64` and
  `layout_align_ge_zeroWidth_aapcs64` (AAPCS64: the larger of their
  declared type's alignment and their explicit alignment, packed or not).
* **The storage unit recorded for a bit-field** (which a volatile access
  reads and writes), for the units `bitFieldUnits` computes from the
  placements, which are the ones the elaborator records: it contains the
  field and lies within the composite (`layout_bitFieldUnit_contains`), and
  in a structure it shares no byte with any other memory location, that
  is with any ordinary member or bit-field outside the field's run
  (`layout_bitFieldUnit_disjoint`).
* **A flexible array member is at the end, with the size rounded as the ABI
  requires:** `layout_flexible_member`, for every member marked as one in a
  composite that passes the elaborator's check `CompositeSpec.flexibleOk`
  (from `layout_flexible`, for a size-0 ordinary member that is last).
* **The size is a multiple of the alignment** (`layout_size_mod_align`),
  **and the alignment is the maximum of the member alignments and any
  aligned attribute (or the packed value)**: `layout_align_le_iff`,
  `layout_align_achieved`, and per kind of member
  `layout_align_ge_attr`, `layout_align_ge_ordinary`,
  `layout_align_ge_packed`, `layout_align_ge_bitField`,
  `layout_align_ge_bitField_packed`; unnamed bit-fields, per target ABI:
  `alignContribution_unnamed` (System V: nothing),
  `alignContribution_bitField_aapcs64` and `layout_align_ge_unnamed_aapcs64`
  (AAPCS64: like a named one).
* **Every member lies within the size:** `layout_within_size`.

Every theorem holds for both target ABIs (`c.abi` is arbitrary) unless its
statement names one.
-/

namespace LeanCFrontend.Layout

/-! ## Auxiliary lemmas -/

/-- A bit position that is a multiple of `8 * a` is a byte boundary whose
byte offset is a multiple of `a`. -/
theorem byte_offset_of_mod {n a : Nat} (h : n % (8 * a) = 0) : n % 8 = 0 ∧ (n / 8) % a = 0 := by
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
  subst hk
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_assoc]; exact Nat.mul_mod_right 8 _
  · rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
    exact Nat.mul_mod_right a k

theorem roundUp_zero (n : Nat) : roundUp n 0 = n := by simp [roundUp]

theorem mod_mul8_of_dvd {n a b : Nat} (h : n % (8 * a) = 0) (hd : b ∣ a) : n % (8 * b) = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.mul_dvd_mul_left 8 hd) (Nat.dvd_of_mod_eq_zero h))

theorem foldl_max_le_iff {α} (g : α → Nat) (l : List α) (init a : Nat) :
    l.foldl (fun m f => max m (g f)) init ≤ a ↔ init ≤ a ∧ ∀ x ∈ l, g x ≤ a := by
  induction l generalizing init with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl, ih, Nat.max_le, List.mem_cons, forall_eq_or_imp, and_assoc]

/-- Explicit alignment on a bit-field of a non-packed structure is honoured
when it and the type's alignment divide one another (both are powers of
two). -/
theorem placeField_bitField_explicit (pos : Nat) (f : FieldSpec) (w : Nat)
    (hb : f.bitWidth = some w) (hw : 0 < w) (hg : f.alignGiven = true) (ha : 0 < f.explicitAlign)
    (hd : f.explicitAlign ∣ f.natAlign ∨ f.natAlign ∣ f.explicitAlign) :
    placeField false pos f % (8 * f.explicitAlign) = 0 := by
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  unfold placeField
  rw [hb]
  have hs : f.bitStartAlign = 8 * f.explicitAlign := by
    simp [FieldSpec.bitStartAlign, hg]
  simp only [hs, Bool.false_eq_true, ite_false]
  have hp := roundUp_mod_pos pos (8 * f.explicitAlign) (by omega)
  split
  · rcases hd with hd | hd
    · by_cases hN : f.natAlign = 0
      · rw [hN, Nat.mul_zero, roundUp_zero]
        exact hp
      · exact mod_mul8_of_dvd (roundUp_mod_pos _ _ (by omega)) hd
    · rw [roundUp_of_mod _ _ (mod_mul8_of_dvd hp hd)]
      exact hp
  · exact hp

/-- A bit-field of a non-packed structure without explicit alignment that
fits in the rest of the current unit starts right where the previous member
ends. -/
theorem placeField_bitField_adjacent (pos : Nat) (f : FieldSpec) (w : Nat)
    (hb : f.bitWidth = some w) (hw : 0 < w) (hg : f.alignGiven = false)
    (hfit : pos % (8 * f.natAlign) + w ≤ 8 * f.size) :
    placeField false pos f = pos := by
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  unfold placeField
  rw [hb]
  have hs : f.bitStartAlign = 1 := by
    simp [FieldSpec.bitStartAlign, hg]
  have hr : roundUp pos 1 = pos := by unfold roundUp; simp
  simp only [hs, hr, Bool.false_eq_true, ite_false]
  exact ite_eq_right_iff.mpr (fun h => absurd h (by omega))

/-- A property of every member of `layout c` follows from the same property
of `placeField` (for a structure) and of offset 0 (for a union). -/
theorem forall_mem_layout (c : CompositeSpec) (Q : FieldSpec → Nat → Prop)
    (hs : c.isUnion = false → ∀ pos f, Q f (placeField (f.isPacked c.packed) pos f))
    (hu : c.isUnion = true → ∀ f, Q f 0) :
    ∀ pl ∈ (layout c).placements, Q pl.spec pl.start := by
  intro pl hpl
  cases h : c.isUnion
  · simp only [layout, placements, h, Bool.false_eq_true, ite_false] at hpl
    exact forall_mem_structPlacements c.packed Q (hs h) c.fields 0 pl hpl
  · simp only [layout, placements, h, ite_true, List.mem_map] at hpl
    obtain ⟨f, _, rfl⟩ := hpl
    exact hu h f

theorem layout_struct_placements (c : CompositeSpec) (hu : c.isUnion = false) :
    (layout c).placements = structPlacements c.packed 0 c.fields := by
  simp [layout, placements, hu]

theorem structPlacements_length (packed : Bool) (fs : List FieldSpec) (pos : Nat) :
    (structPlacements packed pos fs).length = fs.length := by
  induction fs generalizing pos with
  | nil => rfl
  | cons f fs ih => simp [structPlacements, ih]

theorem structPlacements_getElem_zero (packed : Bool) (fs : List FieldSpec) (pos : Nat)
    (h : 0 < (structPlacements packed pos fs).length) :
    (structPlacements packed pos fs)[0].start =
      placeField ((structPlacements packed pos fs)[0].spec.isPacked packed) pos
        (structPlacements packed pos fs)[0].spec := by
  cases fs with
  | nil => simp [structPlacements] at h
  | cons f fs => rfl

theorem structPlacements_getElem_succ (packed : Bool) :
    ∀ (fs : List FieldSpec) (pos i : Nat) (h : i + 1 < (structPlacements packed pos fs).length),
      (structPlacements packed pos fs)[i + 1].start =
        placeField ((structPlacements packed pos fs)[i + 1].spec.isPacked packed)
          (structPlacements packed pos fs)[i].stop (structPlacements packed pos fs)[i + 1].spec := by
  intro fs
  induction fs with
  | nil => intro pos i h; simp [structPlacements] at h
  | cons f fs ih =>
    intro pos i h
    have e : structPlacements packed pos (f :: fs) =
        ⟨f, placeField (f.isPacked packed) pos f⟩ ::
          structPlacements packed (placeField (f.isPacked packed) pos f + f.bits) fs :=
      rfl
    cases i with
    | zero =>
      cases fs with
      | nil => simp [structPlacements] at h
      | cons g gs => rfl
    | succ i =>
      simp only [e, List.getElem_cons_succ]
      exact ih _ i (by simpa [e] using h)

/-! ## Offsets are multiples of the alignment, unless packed -/

/-- PLAN.md, *offsets are multiples of the alignment unless packed*, for
ordinary members: in a non-packed structure or union, an ordinary member's
offset is a whole number of bytes and a multiple of the larger of its
type's alignment and its explicit alignment. -/
theorem layout_ordinary_aligned (c : CompositeSpec) (hp : c.packed = false) :
    ∀ pl ∈ (layout c).placements, pl.spec.bitWidth = none → pl.spec.packed = false →
      0 < pl.spec.natAlign →
      pl.start % 8 = 0 ∧ (pl.start / 8) % max pl.spec.natAlign pl.spec.explicitAlign = 0 := by
  intro pl hpl hb hfp ha
  apply byte_offset_of_mod
  revert hb hfp ha
  exact forall_mem_layout c
    (fun f s => f.bitWidth = none → f.packed = false → 0 < f.natAlign →
      s % (8 * max f.natAlign f.explicitAlign) = 0)
    (fun _ pos f hb hfp ha => by
      rw [hp, isPacked_false f hfp]; exact placeField_ordinary pos f hb ha)
    (fun _ _ _ _ _ => Nat.zero_mod _) pl hpl

/-- PLAN.md, *offsets are multiples of the alignment unless packed*, for
packed members: a packed ordinary member (of a packed structure or union,
or with a `packed` attribute of its own) has an offset that is a whole
number of bytes and a multiple of its explicit alignment (1 when it has
none). -/
theorem layout_packed_aligned (c : CompositeSpec) :
    ∀ pl ∈ (layout c).placements, pl.spec.bitWidth = none → pl.spec.isPacked c.packed = true →
      0 < pl.spec.explicitAlign →
      pl.start % 8 = 0 ∧ (pl.start / 8) % pl.spec.explicitAlign = 0 := by
  intro pl hpl hb hp ha
  apply byte_offset_of_mod
  revert hb hp ha
  exact forall_mem_layout c
    (fun f s => f.bitWidth = none → f.isPacked c.packed = true → 0 < f.explicitAlign →
      s % (8 * f.explicitAlign) = 0)
    (fun _ pos f hb hp ha => by rw [hp]; exact placeField_packed pos f hb ha)
    (fun _ _ _ _ _ => Nat.zero_mod _) pl hpl

/-- PLAN.md, *offsets are multiples of the alignment*, for explicitly
aligned ordinary members of a non-packed composite: the offset is a
multiple of the explicit alignment (`aligned` or `_Alignas`). In a packed
composite this is `layout_packed_aligned`. -/
theorem layout_explicit_aligned (c : CompositeSpec) (hp : c.packed = false) :
    ∀ pl ∈ (layout c).placements, pl.spec.bitWidth = none → pl.spec.packed = false →
      0 < pl.spec.natAlign → 0 < pl.spec.explicitAlign →
      (pl.spec.explicitAlign ∣ pl.spec.natAlign ∨ pl.spec.natAlign ∣ pl.spec.explicitAlign) →
      pl.start % 8 = 0 ∧ (pl.start / 8) % pl.spec.explicitAlign = 0 := by
  intro pl hpl hb hfp ha he hd
  have h := layout_ordinary_aligned c hp pl hpl hb hfp ha
  refine ⟨h.1, ?_⟩
  have hdm : pl.spec.explicitAlign ∣ max pl.spec.natAlign pl.spec.explicitAlign := by
    rcases hd with hd | hd
    · by_cases hle : pl.spec.explicitAlign ≤ pl.spec.natAlign
      · rw [Nat.max_eq_left hle]; exact hd
      · rw [Nat.max_eq_right (by omega)]; exact Nat.dvd_refl _
    · have := Nat.le_of_dvd (by omega) hd
      rw [Nat.max_eq_right this]; exact Nat.dvd_refl _
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdm (Nat.dvd_of_mod_eq_zero h.2))

/-- PLAN.md, *offsets are multiples of the alignment*, for explicitly
aligned bit-fields that are not packed: a bit-field of nonzero width with
an explicit alignment (any, even `aligned(1)`) starts at a multiple of it,
in bits. -/
theorem layout_bitField_explicit_aligned (c : CompositeSpec) (hp : c.packed = false) :
    ∀ pl ∈ (layout c).placements, ∀ w, pl.spec.bitWidth = some w → 0 < w →
      pl.spec.packed = false → pl.spec.alignGiven = true → 0 < pl.spec.explicitAlign →
      (pl.spec.explicitAlign ∣ pl.spec.natAlign ∨ pl.spec.natAlign ∣ pl.spec.explicitAlign) →
      pl.start % (8 * pl.spec.explicitAlign) = 0 :=
  forall_mem_layout c
    (fun f s => ∀ w, f.bitWidth = some w → 0 < w → f.packed = false → f.alignGiven = true →
      0 < f.explicitAlign → (f.explicitAlign ∣ f.natAlign ∨ f.natAlign ∣ f.explicitAlign) →
      s % (8 * f.explicitAlign) = 0)
    (fun _ pos f w hb hw hfp hg ha hd => by
      rw [hp, isPacked_false f hfp]; exact placeField_bitField_explicit pos f w hb hw hg ha hd)
    (fun _ _ _ _ _ _ _ _ _ => Nat.zero_mod _)

/-- PLAN.md, *offsets are multiples of the alignment*, for explicitly
aligned packed bit-fields: an explicit alignment (any, even `aligned(1)`)
on a bit-field of nonzero width is honoured even when it is packed. -/
theorem layout_bitField_explicit_aligned_packed (c : CompositeSpec) :
    ∀ pl ∈ (layout c).placements, ∀ w, pl.spec.bitWidth = some w → 0 < w →
      pl.spec.isPacked c.packed = true → pl.spec.alignGiven = true → 0 < pl.spec.explicitAlign →
      pl.start % (8 * pl.spec.explicitAlign) = 0 :=
  forall_mem_layout c
    (fun f s => ∀ w, f.bitWidth = some w → 0 < w → f.isPacked c.packed = true →
      f.alignGiven = true → 0 < f.explicitAlign → s % (8 * f.explicitAlign) = 0)
    (fun _ pos f w hb hw hp hg ha => by rw [hp]; exact placeField_bitField_packed pos f w hb hw hg ha)
    (fun _ _ _ _ _ _ _ _ => Nat.zero_mod _)

/-- PLAN.md, *offsets are multiples of the alignment unless packed*, for
bit-fields: in a non-packed composite, a bit-field lies within one unit of
its declared type aligned to the type's alignment (its unit's offset is a
multiple of that alignment). -/
theorem layout_bitField_in_unit (c : CompositeSpec) (hp : c.packed = false) :
    ∀ pl ∈ (layout c).placements, ∀ w, pl.spec.bitWidth = some w → pl.spec.packed = false →
      w ≤ 8 * pl.spec.size → 0 < pl.spec.natAlign →
      (pl.spec.explicitAlign ∣ pl.spec.natAlign ∨ pl.spec.natAlign ∣ pl.spec.explicitAlign) →
      pl.start % (8 * pl.spec.natAlign) + w ≤ 8 * pl.spec.size :=
  forall_mem_layout c
    (fun f s => ∀ w, f.bitWidth = some w → f.packed = false → w ≤ 8 * f.size → 0 < f.natAlign →
      (f.explicitAlign ∣ f.natAlign ∨ f.natAlign ∣ f.explicitAlign) →
      s % (8 * f.natAlign) + w ≤ 8 * f.size)
    (fun _ pos f w hb hfp hws ha hd => by
      rw [hp, isPacked_false f hfp]
      cases w with
      | zero =>
        rw [mod_mul8_of_dvd (placeField_zeroWidth false pos f hb ha).1 (zeroWidthAlign_dvd f ha hd)]
        omega
      | succ w => exact placeField_bitField pos f (w + 1) hb (by omega) hws ha)
    (fun _ _ _ _ _ hws _ _ => by rw [Nat.zero_mod]; omega)

/-- PLAN.md, packed bit-field members: a packed bit-field (of a packed
structure, or with a `packed` attribute of its own) of nonzero width
without explicit alignment starts exactly where the previous member
ends. -/
theorem layout_bitField_packed_next (c : CompositeSpec) (hu : c.isUnion = false) :
    ∀ (i : Nat) (h : i + 1 < (layout c).placements.length) (w : Nat),
      (layout c).placements[i + 1].spec.bitWidth = some w → 0 < w →
      (layout c).placements[i + 1].spec.isPacked c.packed = true →
      (layout c).placements[i + 1].spec.alignGiven = false →
      (layout c).placements[i + 1].start = (layout c).placements[i].stop := by
  obtain ⟨u, packed, a, fs⟩ := c
  simp only [layout_struct_placements _ hu]
  intro i h w hb hw hp hg
  rw [structPlacements_getElem_succ, hp]
  exact placeField_bitField_packed_next _ _ w hb hw hg

/-- PLAN.md, bit-fields sharing a storage unit: in a non-packed structure, a
bit-field of nonzero width without explicit alignment that fits in the rest
of the current unit of its declared type starts exactly where the previous
member ends. -/
theorem layout_bitField_adjacent (c : CompositeSpec) (hu : c.isUnion = false)
    (hp : c.packed = false) :
    ∀ (i : Nat) (h : i + 1 < (layout c).placements.length) (w : Nat),
      (layout c).placements[i + 1].spec.bitWidth = some w → 0 < w →
      (layout c).placements[i + 1].spec.packed = false →
      (layout c).placements[i + 1].spec.alignGiven = false →
      (layout c).placements[i].stop % (8 * (layout c).placements[i + 1].spec.natAlign) + w ≤
        8 * (layout c).placements[i + 1].spec.size →
      (layout c).placements[i + 1].start = (layout c).placements[i].stop := by
  obtain ⟨u, packed, a, fs⟩ := c
  simp only at hp
  subst hp
  simp only [layout_struct_placements _ hu]
  intro i h w hb hw hfp hg hfit
  rw [structPlacements_getElem_succ, isPacked_false _ hfp]
  exact placeField_bitField_adjacent _ _ w hb hw hg hfit

/-! ## Members do not overlap -/

/-- PLAN.md, *struct members don't overlap, except bit-fields that share a
storage unit, whose bit ranges are disjoint*: the bit ranges of structure
members are in declaration order and pairwise disjoint. -/
theorem layout_struct_disjoint (c : CompositeSpec) (hu : c.isUnion = false) :
    ∀ (i j : Nat) (hij : i < j) (hj : j < (layout c).placements.length),
      (layout c).placements[i].stop ≤ (layout c).placements[j].start := by
  simp only [layout_struct_placements c hu]
  intro i j hij hj
  exact List.pairwise_iff_getElem.mp (struct_disjoint c.packed c.fields) i j (by omega) hj hij

/-- Every member of a union starts at offset 0. -/
theorem layout_union_start (c : CompositeSpec) (hu : c.isUnion = true) :
    ∀ pl ∈ (layout c).placements, pl.start = 0 :=
  union_starts c hu

/-! ## Zero-width bit-fields -/

/-- PLAN.md, *zero-width bit-fields start the next unit*: a zero-width
bit-field is at a boundary of the larger of its declared type's alignment
and its explicit alignment (packed or not). -/
theorem layout_zeroWidth_aligned (c : CompositeSpec) :
    ∀ pl ∈ (layout c).placements, pl.spec.bitWidth = some 0 → 0 < pl.spec.natAlign →
      pl.start % (8 * pl.spec.zeroWidthAlign) = 0 :=
  forall_mem_layout c
    (fun f s => f.bitWidth = some 0 → 0 < f.natAlign → s % (8 * f.zeroWidthAlign) = 0)
    (fun _ pos f hb ha => (placeField_zeroWidth _ pos f hb ha).1)
    (fun _ _ _ _ => Nat.zero_mod _)

/-- PLAN.md, *zero-width bit-fields start the next unit*: in particular a
zero-width bit-field is at a boundary of its declared type's alignment. -/
theorem layout_zeroWidth_unit_aligned (c : CompositeSpec) :
    ∀ pl ∈ (layout c).placements, pl.spec.bitWidth = some 0 → 0 < pl.spec.natAlign →
      (pl.spec.explicitAlign ∣ pl.spec.natAlign ∨ pl.spec.natAlign ∣ pl.spec.explicitAlign) →
      pl.start % (8 * pl.spec.natAlign) = 0 := by
  intro pl hpl hb ha hd
  exact mod_mul8_of_dvd (layout_zeroWidth_aligned c pl hpl hb ha) (zeroWidthAlign_dvd _ ha hd)

/-- PLAN.md, *zero-width bit-fields start the next unit as the target's
rules say*: a zero-width bit-field moves the position from the end of the
previous member to the next boundary of the larger of its declared type's
alignment and its explicit alignment (both targets place zero-width
bit-fields alike). -/
theorem layout_zeroWidth_next_unit (c : CompositeSpec) (hu : c.isUnion = false) :
    ∀ (i : Nat) (h : i + 1 < (layout c).placements.length),
      (layout c).placements[i + 1].spec.bitWidth = some 0 →
      (layout c).placements[i + 1].start =
        roundUp (layout c).placements[i].stop
          (8 * (layout c).placements[i + 1].spec.zeroWidthAlign) := by
  simp only [layout_struct_placements c hu]
  intro i h hb
  rw [structPlacements_getElem_succ]
  unfold placeField
  rw [hb]
  rfl

/-- Without explicit alignment, the zero-width bit-field goes exactly to
the next boundary of its declared type's alignment. -/
theorem layout_zeroWidth_next_unit_plain (c : CompositeSpec) (hu : c.isUnion = false) :
    ∀ (i : Nat) (h : i + 1 < (layout c).placements.length),
      (layout c).placements[i + 1].spec.bitWidth = some 0 →
      (layout c).placements[i + 1].spec.explicitAlign ≤ 1 →
      0 < (layout c).placements[i + 1].spec.natAlign →
      (layout c).placements[i + 1].start =
        roundUp (layout c).placements[i].stop (8 * (layout c).placements[i + 1].spec.natAlign) := by
  intro i h hb he ha
  rw [layout_zeroWidth_next_unit c hu i h hb]
  have h1 : (layout c).placements[i + 1].spec.zeroWidthAlign =
      (layout c).placements[i + 1].spec.natAlign := by
    unfold FieldSpec.zeroWidthAlign; omega
  rw [h1]

/-- PLAN.md, *zero-width bit-fields start the next unit*: every member after
a zero-width bit-field starts at or after the unit boundary it moved to. -/
theorem layout_after_zeroWidth (c : CompositeSpec) (hu : c.isUnion = false) :
    ∀ (i j : Nat) (hij : i < j) (hj : j < (layout c).placements.length),
      (layout c).placements[i].spec.bitWidth = some 0 →
      (layout c).placements[i].start ≤ (layout c).placements[j].start := by
  intro i j hij hj hb
  have := layout_struct_disjoint c hu i j hij hj
  simp only [Placement.stop, FieldSpec.bits, hb] at this
  omega

/-- System V: a zero-width bit-field contributes nothing to the
composite's alignment. -/
theorem alignContribution_zeroWidth (packed : Bool) (f : FieldSpec) (hb : f.bitWidth = some 0) :
    f.alignContribution .sysv packed = 1 := by
  simp [FieldSpec.alignContribution, hb]

/-- System V: an unnamed bit-field contributes nothing to the composite's
alignment. -/
theorem alignContribution_unnamed (packed : Bool) (f : FieldSpec) (w : Nat)
    (hb : f.bitWidth = some w) (hn : f.named = false) :
    f.alignContribution .sysv packed = 1 := by
  simp [FieldSpec.alignContribution, hb, hn]

/-- AAPCS64: a zero-width bit-field contributes its declared type's
alignment and its explicit alignment, packed or not. -/
theorem alignContribution_zeroWidth_aapcs64 (packed : Bool) (f : FieldSpec)
    (hb : f.bitWidth = some 0) :
    f.alignContribution .aapcs64 packed = max f.natAlign f.explicitAlign := by
  simp [FieldSpec.alignContribution, FieldSpec.zeroWidthAlign, hb]

/-- AAPCS64: a bit-field of nonzero width, named or not, contributes like
an ordinary member. -/
theorem alignContribution_bitField_aapcs64 (packed : Bool) (f : FieldSpec) (w : Nat)
    (hb : f.bitWidth = some w) (hw : w ≠ 0) :
    f.alignContribution .aapcs64 packed = f.effAlign (f.isPacked packed) := by
  simp [FieldSpec.alignContribution, hb, hw]

/-- AAPCS64, PLAN.md *the alignment is the maximum of the member
alignments*: a zero-width bit-field's declared type and explicit alignment
bound the composite's alignment from below, packed or not. -/
theorem layout_align_ge_zeroWidth_aapcs64 (c : CompositeSpec) (ha : c.abi = .aapcs64) :
    ∀ f ∈ c.fields, f.bitWidth = some 0 → max f.natAlign f.explicitAlign ≤ (layout c).align := by
  intro f hf hb
  have := align_ge_member c f hf
  rwa [ha, alignContribution_zeroWidth_aapcs64 _ f hb] at this

/-- AAPCS64: an unnamed bit-field of nonzero width bounds the composite's
alignment from below like a named one: by its type's and explicit
alignment, or in a packed composite by its explicit alignment. -/
theorem layout_align_ge_unnamed_aapcs64 (c : CompositeSpec) (ha : c.abi = .aapcs64) :
    ∀ f ∈ c.fields, ∀ w, f.bitWidth = some w → w ≠ 0 →
      f.effAlign (f.isPacked c.packed) ≤ (layout c).align := by
  intro f hf w hb hw
  have := align_ge_member c f hf
  rwa [ha, alignContribution_bitField_aapcs64 _ f w hb hw] at this

/-! ## Flexible array members -/

/-- PLAN.md, *a flexible array member is at the end, with the size rounded
as the ABI requires*: a flexible array member (an ordinary member of size 0)
declared last is the last placement; it starts on a byte boundary at or
after the end of every member, and the structure's size is its offset
rounded up to the structure's alignment. -/
theorem layout_flexible (c : CompositeSpec) (pre : List FieldSpec) (fam : FieldSpec)
    (hu : c.isUnion = false) (hf : c.fields = pre ++ [fam]) (hb : fam.bitWidth = none)
    (hs : fam.size = 0) (he : 0 < fam.explicitAlign) :
    ∃ s, (layout c).placements.getLast? = some ⟨fam, s⟩ ∧
      (∀ pl ∈ (layout c).placements, pl.stop ≤ s) ∧ s % 8 = 0 ∧
      (layout c).size = roundUp (s / 8) (layout c).align := by
  let s := placeField (fam.isPacked c.packed) (structEnd c.packed 0 pre) fam
  have hpl : (layout c).placements = structPlacements c.packed 0 pre ++ [⟨fam, s⟩] := by
    rw [layout_struct_placements c hu, hf, structPlacements_append]
    rfl
  have hs8 : s % 8 = 0 := by
    apply mod_of_mul_mod (a := fam.effAlign (fam.isPacked c.packed))
    show placeField (fam.isPacked c.packed) (structEnd c.packed 0 pre) fam % _ = 0
    unfold placeField
    rw [hb]
    apply roundUp_mod_pos
    have : 0 < fam.effAlign (fam.isPacked c.packed) := by
      unfold FieldSpec.effAlign
      split
      · exact he
      · have := Nat.le_max_right fam.natAlign fam.explicitAlign; omega
    omega
  refine ⟨s, ?_, ?_, hs8, ?_⟩
  · rw [hpl]; exact List.getLast?_concat
  · intro pl h
    rw [hpl, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact flexible_at_end c.packed pre fam pl h
    · simp [Placement.stop, FieldSpec.bits, hb, hs]
  · rw [flexible_size c pre fam hu hf hb hs]
    have : bytesOfBits s = s / 8 := by unfold bytesOfBits; omega
    rw [this]

/-- PLAN.md, *a flexible array member is at the end, with the size rounded
as the ABI requires*, for the members the elaborator marks as flexible
array members (`FieldSpec.flexible`), in every composite it lays out (it
checks `CompositeSpec.flexibleOk` first): such a member is the last
placement of a structure; it starts on a byte boundary at or after the end
of every member, and the structure's size is its offset rounded up to the
structure's alignment. -/
theorem layout_flexible_member (c : CompositeSpec) (hok : c.flexibleOk = true) :
    ∀ pl ∈ (layout c).placements, pl.spec.flexible = true →
      c.isUnion = false ∧ (layout c).placements.getLast? = some pl ∧
      (∀ pl' ∈ (layout c).placements, pl'.stop ≤ pl.start) ∧ pl.start % 8 = 0 ∧
      (layout c).size = roundUp (pl.start / 8) (layout c).align := by
  intro pl hpl hflex
  have hmem : pl.spec ∈ c.fields := by
    rw [← layout_specs c]; exact List.mem_map_of_mem hpl
  unfold CompositeSpec.flexibleOk at hok
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨hpre, hlast⟩ := hok
  rcases List.eq_nil_or_concat c.fields with hnil | ⟨pre, fam, hf⟩
  · rw [hnil] at hmem; cases hmem
  rw [List.concat_eq_append] at hf
  rw [hf, List.dropLast_concat] at hpre
  rw [hf, List.getLast?_concat] at hlast
  simp only [Option.all_some, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hlast
  -- The flexible member is `fam`: no member of `pre` is flexible.
  have hspec : pl.spec = fam := by
    rw [hf] at hmem
    rcases List.mem_append.mp hmem with h | h
    · have := hpre _ h; rw [hflex] at this; cases this
    · simpa using h
  have hfam : fam.flexible = true := hspec ▸ hflex
  rcases hlast with h | ⟨⟨⟨hu, hb⟩, hs⟩, he⟩
  · rw [hfam] at h; cases h
  have hu' : c.isUnion = false := by simpa using hu
  obtain ⟨s, hl, hall, h8, hsize⟩ := layout_flexible c pre fam hu' hf hb hs he
  -- `pl` is the last placement: the others have the specs of `pre`.
  have hpl' : pl = ⟨fam, s⟩ := by
    have hpls : (layout c).placements = structPlacements c.packed 0 pre ++
        [⟨fam, placeField (fam.isPacked c.packed) (structEnd c.packed 0 pre) fam⟩] := by
      rw [layout_struct_placements c hu', hf, structPlacements_append]; rfl
    have hs' : s = placeField (fam.isPacked c.packed) (structEnd c.packed 0 pre) fam := by
      rw [hpls, List.getLast?_concat] at hl
      simp only [Option.some.injEq, Placement.mk.injEq] at hl
      exact hl.2.symm
    rw [hpls] at hpl
    rcases List.mem_append.mp hpl with h | h
    · have : pl.spec ∈ pre := by
        rw [← structPlacements_specs c.packed pre 0]; exact List.mem_map_of_mem h
      have := hpre _ this; rw [hflex] at this; cases this
    · rw [hs']; simpa using h
  subst hpl'
  exact ⟨hu', hl, hall, h8, hsize⟩

/-! ## Size and alignment -/

/-- PLAN.md, *the size is a multiple of the alignment* (of a structure or
union). -/
theorem layout_size_mod_align (c : CompositeSpec) (h : 0 < c.alignAttr) :
    (layout c).size % (layout c).align = 0 :=
  size_mod_align c h

/-- PLAN.md, *the alignment is the maximum of the member alignments and any
aligned attribute*: the alignment is at most `a` exactly when the attribute
and every member's contribution are. -/
theorem layout_align_le_iff (c : CompositeSpec) (a : Nat) :
    (layout c).align ≤ a ↔ c.alignAttr ≤ a ∧ ∀ f ∈ c.fields, f.alignContribution c.abi c.packed ≤ a :=
  foldl_max_le_iff _ _ _ _

/-- PLAN.md, *the alignment is the maximum*: it is attained, by the
attribute or by a member's contribution. -/
theorem layout_align_achieved (c : CompositeSpec) :
    (layout c).align = c.alignAttr ∨
      ∃ f ∈ c.fields, (layout c).align = f.alignContribution c.abi c.packed :=
  align_achieved c

/-- PLAN.md, *the alignment includes any aligned attribute*. -/
theorem layout_align_ge_attr (c : CompositeSpec) : c.alignAttr ≤ (layout c).align :=
  align_ge_attr c

/-- PLAN.md, *the alignment is the maximum of the member alignments*, for
ordinary members that are not packed. -/
theorem layout_align_ge_ordinary (c : CompositeSpec) (hp : c.packed = false) :
    ∀ f ∈ c.fields, f.bitWidth = none → f.packed = false →
      max f.natAlign f.explicitAlign ≤ (layout c).align := by
  intro f hf hb hfp
  have := align_ge_member c f hf
  simpa [FieldSpec.alignContribution, FieldSpec.effAlign, FieldSpec.isPacked, hb, hp, hfp] using this

/-- PLAN.md, *the alignment is the maximum of the member alignments … (or
the packed value)*, for packed ordinary members: only their explicit
alignment counts. -/
theorem layout_align_ge_packed (c : CompositeSpec) :
    ∀ f ∈ c.fields, f.bitWidth = none → f.isPacked c.packed = true →
      f.explicitAlign ≤ (layout c).align := by
  intro f hf hb hp
  have := align_ge_member c f hf
  simpa [FieldSpec.alignContribution, FieldSpec.effAlign, hb, hp] using this

/-- PLAN.md, *the alignment is the maximum of the member alignments*, for
named bit-fields of nonzero width that are not packed. -/
theorem layout_align_ge_bitField (c : CompositeSpec) (hp : c.packed = false) :
    ∀ f ∈ c.fields, ∀ w, f.bitWidth = some w → w ≠ 0 → f.named = true → f.packed = false →
      max f.natAlign f.explicitAlign ≤ (layout c).align := by
  intro f hf w hb hw hn hfp
  have := align_ge_member c f hf
  cases h : c.abi <;> simpa [FieldSpec.alignContribution, FieldSpec.effAlign, FieldSpec.isPacked,
    hb, hp, hn, hw, hfp, h] using this

/-- PLAN.md, *the alignment is the maximum … (or the packed value)*, for
named packed bit-fields of nonzero width: only their explicit alignment
counts. -/
theorem layout_align_ge_bitField_packed (c : CompositeSpec) :
    ∀ f ∈ c.fields, ∀ w, f.bitWidth = some w → w ≠ 0 → f.named = true →
      f.isPacked c.packed = true → f.explicitAlign ≤ (layout c).align := by
  intro f hf w hb hw hn hp
  have := align_ge_member c f hf
  cases h : c.abi <;> simpa [FieldSpec.alignContribution, FieldSpec.effAlign, hb, hp, hn, hw, h]
    using this

/-! ## Members lie within the size -/

/-- PLAN.md, *every member lies within the size* (of a structure or
union). -/
theorem layout_within_size (c : CompositeSpec) :
    ∀ pl ∈ (layout c).placements, pl.stop ≤ 8 * (layout c).size :=
  within_size c

/-! ## The storage unit of a bit-field -/

theorem unitStart_mod8 (start n : Nat) : (start / (8 * n) * (8 * n)) % 8 = 0 := by
  rw [Nat.mul_comm 8 n, ← Nat.mul_assoc]
  exact Nat.mul_mod_left _ _

/-- The storage unit contains the field's bits. -/
theorem bitFieldUnit_contains (align size lo hi : Nat) (f : FieldSpec) (start : Nat) :
    8 * (bitFieldUnit align size lo hi f start).1 ≤ start ∧
      start + f.bits ≤ 8 * ((bitFieldUnit align size lo hi f start).1 +
        (bitFieldUnit align size lo hi f start).2) := by
  unfold bitFieldUnit
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨_, hfit⟩, _⟩, _⟩, _⟩, _⟩ := h
    have h8 := unitStart_mod8 start f.natAlign
    have hle : naturalUnitStart f start ≤ start := Nat.div_mul_le_self _ _
    unfold naturalUnitStart at hfit hle ⊢
    dsimp only
    omega
  · unfold byteCover bytesOfBits
    dsimp only
    omega

/-- The storage unit lies within the composite, for a field within it. -/
theorem bitFieldUnit_within (align size lo hi : Nat) (f : FieldSpec) (start : Nat)
    (h : start + f.bits ≤ 8 * size) :
    (bitFieldUnit align size lo hi f start).1 + (bitFieldUnit align size lo hi f start).2 ≤ size := by
  unfold bitFieldUnit
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.2
  · unfold byteCover bytesOfBits
    dsimp only
    omega

/-- The storage unit is either the naturally aligned unit, which lies within
the free bytes `[lo, hi)`, or the bytes that cover the field. -/
theorem bitFieldUnit_cases (align size lo hi : Nat) (f : FieldSpec) (start : Nat) :
    (lo ≤ (bitFieldUnit align size lo hi f start).1 ∧
      (bitFieldUnit align size lo hi f start).1 + (bitFieldUnit align size lo hi f start).2 ≤ hi) ∨
    bitFieldUnit align size lo hi f start = byteCover start f.bits := by
  unfold bitFieldUnit
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact .inl ⟨h.1.1.2, h.1.2⟩
  · exact .inr rfl

/-- The storage unit is either the naturally aligned unit, at an offset
that is a multiple of the declared type's alignment, which is at most the
composite's (so the unit is aligned in every object of the composite), or
the bytes that cover the field. -/
theorem bitFieldUnit_aligned (align size lo hi : Nat) (f : FieldSpec) (start : Nat) :
    (f.natAlign ≤ align ∧ (bitFieldUnit align size lo hi f start).1 % f.natAlign = 0) ∨
    bitFieldUnit align size lo hi f start = byteCover start f.bits := by
  unfold bitFieldUnit
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine .inl ⟨h.2, ?_⟩
    unfold naturalUnitStart
    rw [Nat.mul_comm 8 f.natAlign, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide)]
    exact Nat.mul_mod_left _ _
  · exact .inr rfl

theorem runLows_length (size : Nat) :
    ∀ (l : List Placement) (cur base : Nat), (runLows size cur base l).length = l.length
  | [], _, _ => rfl
  | _ :: rest, _, _ => by simp [runLows, runLows_length size rest]

theorem runHighs_length (size : Nat) :
    ∀ (l : List Placement), (runHighs size l).1.length = l.length
  | [] => rfl
  | _ :: rest => by simp [runHighs, runHighs_length size rest]

/-- What `runLows` computes: the value for member `i` is at least the end of
every memory location `j < i` separated from `i` by a member that is not in
a run (`k` with `j ≤ k < i`). -/
theorem runLows_spec (size : Nat) :
    ∀ (l : List Placement) (cur base : Nat), base ≤ cur →
      ∀ (i : Nat) (hi : i < (runLows size cur base l).length),
        base ≤ (runLows size cur base l)[i] ∧
        ((∃ k, k < i ∧ ∃ hk : k < l.length, l[k].inRun = false) →
          cur ≤ (runLows size cur base l)[i]) ∧
        (∀ j (r : Nat × Nat) (hjl : j < l.length),
          l[j].location size (j + 1 == l.length) = some r →
          (∃ k, j ≤ k ∧ k < i ∧ ∃ hk : k < l.length, l[k].inRun = false) →
          r.2 ≤ (runLows size cur base l)[i]) := by
  intro l
  induction l with
  | nil => intro _ _ _ i hi; simp [runLows] at hi
  | cons p rest ih =>
    intro cur base hbc i hi
    -- The accumulators after `p`.
    have hcur : cur ≤ max cur (locEnd (p.location size rest.isEmpty)) := Nat.le_max_left _ _
    have hbase' : (if p.inRun then base else max cur (locEnd (p.location size rest.isEmpty))) ≤
        max cur (locEnd (p.location size rest.isEmpty)) := by
      split <;> omega
    have hbb' : base ≤ (if p.inRun then base else max cur (locEnd (p.location size rest.isEmpty))) := by
      split <;> omega
    cases i with
    | zero =>
      refine ⟨by simp [runLows], ?_, ?_⟩
      · intro ⟨k, hk, _⟩; omega
      · intro j r hjl hloc ⟨k, _, hk, _⟩; omega
    | succ i =>
      have hi' : i < (runLows size (max cur (locEnd (p.location size rest.isEmpty)))
          (if p.inRun then base else max cur (locEnd (p.location size rest.isEmpty))) rest).length := by
        simp [runLows] at hi; simpa [runLows_length] using hi
      obtain ⟨ha, hb, hc⟩ := ih _ _ hbase' i hi'
      have he : (runLows size cur base (p :: rest))[i + 1] =
          (runLows size (max cur (locEnd (p.location size rest.isEmpty)))
            (if p.inRun then base else max cur (locEnd (p.location size rest.isEmpty))) rest)[i] := by
        simp [runLows]
      rw [he]
      -- A member not in a run at index 0 (`p`) raises the base to `cur'`.
      have hk0 : p.inRun = false → max cur (locEnd (p.location size rest.isEmpty)) ≤
          (runLows size (max cur (locEnd (p.location size rest.isEmpty)))
            (if p.inRun then base else max cur (locEnd (p.location size rest.isEmpty))) rest)[i] := by
        intro hp
        simpa [hp] using ha
      refine ⟨Nat.le_trans hbb' ha, ?_, ?_⟩
      · intro ⟨k, hk, hkl, hkr⟩
        cases k with
        | zero => exact Nat.le_trans hcur (hk0 (by simpa using hkr))
        | succ k =>
          exact Nat.le_trans hcur (hb ⟨k, by omega, by simpa using hkl, by simpa using hkr⟩)
      · intro j r hjl hloc ⟨k, hjk, hki, hkl, hkr⟩
        cases j with
        | zero =>
          have hr : r.2 ≤ max cur (locEnd (p.location size rest.isEmpty)) := by
            have : p.location size rest.isEmpty = some r := by
              cases rest <;> simpa using hloc
            rw [this]; exact Nat.le_max_right _ _
          cases k with
          | zero => exact Nat.le_trans hr (hk0 (by simpa using hkr))
          | succ k =>
            exact Nat.le_trans hr (hb ⟨k, by omega, by simpa using hkl, by simpa using hkr⟩)
        | succ j =>
          cases k with
          | zero => omega
          | succ k =>
            exact hc j r (by simpa using hjl) (by simpa using hloc)
              ⟨k, by omega, by omega, by simpa using hkl, by simpa using hkr⟩

/-- What `runHighs` computes: the value for member `i` is at most the start
of every memory location `j > i` separated from `i` by a member that is not
in a run (`k` with `i < k ≤ j`). -/
theorem runHighs_spec (size : Nat) :
    ∀ (l : List Placement),
      (∀ j (r : Nat × Nat) (hjl : j < l.length),
        l[j].location size (j + 1 == l.length) = some r → (runHighs size l).2.1 ≤ r.1) ∧
      (∀ j (r : Nat × Nat) (hjl : j < l.length),
        l[j].location size (j + 1 == l.length) = some r →
        (∃ k, k ≤ j ∧ ∃ hk : k < l.length, l[k].inRun = false) → (runHighs size l).2.2 ≤ r.1) ∧
      (∀ (i : Nat) (hi : i < (runHighs size l).1.length) j (r : Nat × Nat) (hjl : j < l.length),
        l[j].location size (j + 1 == l.length) = some r →
        (∃ k, i < k ∧ k ≤ j ∧ ∃ hk : k < l.length, l[k].inRun = false) →
        (runHighs size l).1[i] ≤ r.1) := by
  intro l
  induction l with
  | nil => exact ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h, fun _ h => by simp [runHighs] at h⟩
  | cons p rest ih =>
    obtain ⟨h1, h3, h2⟩ := ih
    have hloc0 : ∀ r, (p :: rest)[0].location size (0 + 1 == (p :: rest).length) = some r →
        p.location size rest.isEmpty = some r := by
      intro r h; cases rest <;> simpa using h
    have hcur : ∀ r, p.location size rest.isEmpty = some r →
        min (runHighs size rest).2.1 (locStart size (p.location size rest.isEmpty)) ≤ r.1 := by
      intro r h; rw [h]; exact Nat.min_le_right _ _
    have hcur1 : ∀ j r (hjl : j < rest.length), rest[j].location size (j + 1 == rest.length) = some r →
        min (runHighs size rest).2.1 (locStart size (p.location size rest.isEmpty)) ≤ r.1 :=
      fun j r hjl h => Nat.le_trans (Nat.min_le_left _ _) (h1 j r hjl h)
    simp only [runHighs]
    refine ⟨?_, ?_, ?_⟩
    · intro j r hjl hloc
      cases j with
      | zero => exact hcur r (hloc0 r hloc)
      | succ j => exact hcur1 j r (by simpa using hjl) (by simpa using hloc)
    · intro j r hjl hloc ⟨k, hkj, hkl, hkr⟩
      split
      · rename_i hp
        cases k with
        | zero => simp [hp] at hkr
        | succ k =>
          cases j with
          | zero => omega
          | succ j =>
            exact h3 j r (by simpa using hjl) (by simpa using hloc)
              ⟨k, by omega, by simpa using hkl, by simpa using hkr⟩
      · cases j with
        | zero => exact hcur r (hloc0 r hloc)
        | succ j => exact hcur1 j r (by simpa using hjl) (by simpa using hloc)
    · intro i hi j r hjl hloc ⟨k, hik, hkj, hkl, hkr⟩
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j =>
          cases k with
          | zero => omega
          | succ k =>
            simpa using h3 j r (by simpa using hjl) (by simpa using hloc)
              ⟨k, by omega, by simpa using hkl, by simpa using hkr⟩
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          cases k with
          | zero => omega
          | succ k =>
            simpa using h2 i (by simpa using hi) j r (by simpa using hjl) (by simpa using hloc)
              ⟨k, by omega, by omega, by simpa using hkl, by simpa using hkr⟩

theorem location_fst (size : Nat) (last : Bool) (p : Placement) (r : Nat × Nat)
    (h : p.location size last = some r) : r.1 = p.start / 8 := by
  unfold Placement.location at h
  split at h
  · simp only [Option.some.injEq] at h; rw [← h]
  · simp at h
  · simp only [Option.some.injEq] at h; rw [← h]

/-- The members of a structure that are not in a run (ordinary members and
zero-width bit-fields) start on a byte boundary, given that every explicit
alignment is positive (it defaults to 1). -/
theorem layout_nonRun_byte (c : CompositeSpec) (ha : ∀ f ∈ c.fields, 0 < f.explicitAlign) :
    ∀ pl ∈ (layout c).placements, pl.inRun = false → pl.start % 8 = 0 := by
  intro pl hpl hr
  have hf : pl.spec ∈ c.fields := by
    rw [← layout_specs c]; exact List.mem_map_of_mem hpl
  have he := ha _ hf
  revert hr he
  refine forall_mem_layout c
    (fun f s => (match f.bitWidth with | some w => w != 0 | none => false) = false →
      0 < f.explicitAlign → s % 8 = 0) ?_ (fun _ _ _ _ => Nat.zero_mod _) pl hpl
  intro _ pos f hr he
  unfold placeField
  split
  · apply mod_of_mul_mod (a := f.effAlign (f.isPacked c.packed))
    apply roundUp_mod_pos
    have : 0 < f.effAlign (f.isPacked c.packed) := by
      unfold FieldSpec.effAlign; split
      · exact he
      · have := Nat.le_max_right f.natAlign f.explicitAlign; omega
    omega
  · apply mod_of_mul_mod (a := f.zeroWidthAlign)
    apply roundUp_mod_pos
    have := Nat.le_max_right f.natAlign f.explicitAlign
    unfold FieldSpec.zeroWidthAlign; omega
  · simp_all

section separation
variable (size : Nat) (pls : List Placement)
  (hpw : pls.Pairwise (fun a b => a.stop ≤ b.start))
  (hal : ∀ p ∈ pls, p.inRun = false → p.start % 8 = 0)
include hpw hal

/-- A memory location before member `i`, separated from it by a member not
in a run, ends at or before the byte that holds `i`'s first bit. -/
theorem location_end_before (i j k : Nat) (hi : i < pls.length) (hj : j < pls.length)
    (hk : k < pls.length) (hjk : j ≤ k) (hki : k < i) (hkr : pls[k].inRun = false)
    (r : Nat × Nat) (hloc : pls[j].location size (j + 1 == pls.length) = some r) :
    r.2 ≤ pls[i].start / 8 := by
  have hord := fun a b (ha : a < pls.length) (hb : b < pls.length) (hab : a < b) =>
    List.pairwise_iff_getElem.mp hpw a b ha hb hab
  have hlast : (j + 1 == pls.length) = false := by simp; omega
  rw [hlast] at hloc
  have hji := hord j i hj hi (by omega)
  have hki' := hord k i hk hi hki
  have hk8 := hal _ (List.getElem_mem hk) hkr
  unfold Placement.stop FieldSpec.bits at hji hki'
  unfold Placement.location at hloc
  revert hji hloc
  cases hb : pls[j].spec.bitWidth with
  | none =>
    intro hloc hji
    have hj8 : pls[j].start % 8 = 0 := hal _ (List.getElem_mem hj) (by simp [Placement.inRun, hb])
    simp only [Option.some.injEq] at hloc
    rw [← hloc]
    dsimp only at hji ⊢
    split <;> (try simp only [Bool.false_eq_true, ↓reduceIte]) <;> omega
  | some w =>
    intro hloc hji
    cases w with
    | zero => simp at hloc
    | succ w =>
      simp only [Option.some.injEq] at hloc
      rw [← hloc]
      have hjk' : j < k := by
        rcases Nat.lt_or_eq_of_le hjk with h | h
        · exact h
        · subst h; simp [Placement.inRun, hb] at hkr
      have := hord j k hj hk hjk'
      unfold Placement.stop FieldSpec.bits at this
      rw [hb] at this
      dsimp only at this ⊢
      revert hki'
      split <;> (intro hki'; unfold bytesOfBits; omega)

/-- A memory location after member `i`, separated from it by a member not
in a run, starts at or after the byte after `i`'s last bit. -/
theorem location_start_after (i j k : Nat) (hi : i < pls.length) (hj : j < pls.length)
    (hk : k < pls.length) (hik : i < k) (hkj : k ≤ j) (hkr : pls[k].inRun = false)
    (r : Nat × Nat) (hloc : pls[j].location size (j + 1 == pls.length) = some r) :
    bytesOfBits pls[i].stop ≤ r.1 := by
  have hord := fun a b (ha : a < pls.length) (hb : b < pls.length) (hab : a < b) =>
    List.pairwise_iff_getElem.mp hpw a b ha hb hab
  rw [location_fst _ _ _ _ hloc]
  have hik' := hord i k hi hk hik
  have hk8 := hal _ (List.getElem_mem hk) hkr
  unfold bytesOfBits
  rcases Nat.lt_or_eq_of_le hkj with h | h
  · have hkj' := hord k j hk hj h
    unfold Placement.stop at hkj'
    omega
  · subst h
    omega

end separation

/-- The storage units of a structure's members, as `bitFieldUnits` computes
them, one per member. -/
theorem bitFieldUnits_getElem (align size : Nat) (pls : List Placement) (i : Nat)
    (h : i < (bitFieldUnits false align size pls).length) :
    ∃ (h1 : i < pls.length) (h2 : i < (runLows size 0 0 pls).length)
      (h3 : i < (runHighs size pls).1.length),
      (bitFieldUnits false align size pls)[i] =
        bitFieldUnit align size (runLows size 0 0 pls)[i] (runHighs size pls).1[i] pls[i].spec pls[i].start := by
  have hl : (bitFieldUnits false align size pls).length = pls.length := by
    simp [bitFieldUnits, runLows_length, runHighs_length]
  have h1 : i < pls.length := hl ▸ h
  refine ⟨h1, by rw [runLows_length]; exact h1, by rw [runHighs_length]; exact h1, ?_⟩
  simp [bitFieldUnits]

theorem bitFieldUnits_getElem_any (isUnion : Bool) (align size : Nat) (pls : List Placement) (i : Nat)
    (h : i < (bitFieldUnits isUnion align size pls).length) :
    ∃ lo hi, (bitFieldUnits isUnion align size pls)[i] =
      bitFieldUnit align size lo hi (pls[i]'(by
        unfold bitFieldUnits at h; split at h <;> simpa [runLows_length, runHighs_length] using h)).spec
        (pls[i]'(by
        unfold bitFieldUnits at h; split at h <;> simpa [runLows_length, runHighs_length] using h)).start := by
  cases isUnion
  · obtain ⟨_, _, _, he⟩ := bitFieldUnits_getElem align size pls i h
    exact ⟨_, _, he⟩
  · exact ⟨0, size, by simp [bitFieldUnits]⟩

theorem bitFieldUnits_length (isUnion : Bool) (align size : Nat) (pls : List Placement) :
    (bitFieldUnits isUnion align size pls).length = pls.length := by
  unfold bitFieldUnits
  split <;> simp [runLows_length, runHighs_length]

/-- PLAN.md (*Proofs: Layout*) and docs/AST.md, *the storage unit recorded
for a bit-field*: for every member `i` of every composite, the unit that
`bitFieldUnits` computes (the one the elaborator records) contains the
member's bits and lies within the composite. -/
theorem layout_bitFieldUnit_contains (c : CompositeSpec) :
    ∀ (i : Nat) (h : i < (bitFieldUnits c.isUnion (layout c).align (layout c).size (layout c).placements).length),
      8 * (bitFieldUnits c.isUnion (layout c).align (layout c).size (layout c).placements)[i].1 ≤
          ((layout c).placements[i]'(by rwa [bitFieldUnits_length] at h)).start ∧
        ((layout c).placements[i]'(by rwa [bitFieldUnits_length] at h)).stop ≤
          8 * ((bitFieldUnits c.isUnion (layout c).align (layout c).size (layout c).placements)[i].1 +
            (bitFieldUnits c.isUnion (layout c).align (layout c).size (layout c).placements)[i].2) ∧
        (bitFieldUnits c.isUnion (layout c).align (layout c).size (layout c).placements)[i].1 +
            (bitFieldUnits c.isUnion (layout c).align (layout c).size (layout c).placements)[i].2 ≤
          (layout c).size := by
  intro i h
  have hi : i < (layout c).placements.length := by rwa [bitFieldUnits_length] at h
  have hw := layout_within_size c _ (List.getElem_mem hi)
  have key := bitFieldUnits_getElem_any c.isUnion (layout c).align (layout c).size (layout c).placements i h
  obtain ⟨lo, hi', he⟩ := key
  rw [he]
  have hc := bitFieldUnit_contains (layout c).align (layout c).size lo hi' (layout c).placements[i].spec
    (layout c).placements[i].start
  refine ⟨hc.1, hc.2, bitFieldUnit_within _ _ _ _ _ _ hw⟩

/-- PLAN.md (*Proofs: Layout*) and docs/AST.md, *a volatile access to a
bit-field touches no other member*: in a structure, the storage unit that
`bitFieldUnits` computes for member `i` (the one the elaborator records)
shares no byte with any other memory location (C11 3.14): with the bytes of
every member `j` that is a memory location (`Placement.location`: an
ordinary member, or a bit-field of nonzero width) and is not in `i`'s run
of adjacent nonzero-width bit-fields, that is, some member `k` between
them, `j` included, is not in a run. The one hypothesis is that explicit
alignments are positive (they default to 1). -/
theorem layout_bitFieldUnit_disjoint (c : CompositeSpec) (hu : c.isUnion = false)
    (ha : ∀ f ∈ c.fields, 0 < f.explicitAlign) :
    ∀ (i j : Nat) (h : i < (bitFieldUnits c.isUnion (layout c).align (layout c).size (layout c).placements).length)
      (hj : j < (layout c).placements.length) (r : Nat × Nat),
      (layout c).placements[j].location (layout c).size (j + 1 == (layout c).placements.length) =
        some r →
      (∃ k, ((j ≤ k ∧ k < i) ∨ (i < k ∧ k ≤ j)) ∧
        ∃ hk : k < (layout c).placements.length, (layout c).placements[k].inRun = false) →
      bytesDisjoint (bitFieldUnits c.isUnion (layout c).align (layout c).size (layout c).placements)[i].1
        (bitFieldUnits c.isUnion (layout c).align (layout c).size (layout c).placements)[i].2 r.1 r.2 = true := by
  intro i j h hj r hloc hsep
  have hpw : (layout c).placements.Pairwise (fun a b => a.stop ≤ b.start) := by
    rw [layout_struct_placements c hu]; exact struct_disjoint _ _
  have hal := layout_nonRun_byte c ha
  have h' : i < (bitFieldUnits false (layout c).align (layout c).size (layout c).placements).length := by
    simpa [hu] using h
  obtain ⟨hi, h2, h3, he⟩ := bitFieldUnits_getElem (layout c).align (layout c).size (layout c).placements i h'
  simp only [hu]
  rw [he]
  obtain ⟨k, hk, hkl, hkr⟩ := hsep
  unfold bytesDisjoint
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  rcases bitFieldUnit_cases (layout c).align (layout c).size (runLows (layout c).size 0 0 (layout c).placements)[i]
      (runHighs (layout c).size (layout c).placements).1[i] (layout c).placements[i].spec
      (layout c).placements[i].start with ⟨hlo, hhi⟩ | hcov
  · rcases hk with ⟨hjk, hki⟩ | ⟨hik, hkj⟩
    · have := ((runLows_spec (layout c).size (layout c).placements 0 0 (Nat.le_refl 0) i h2).2.2
        j r hj hloc ⟨k, hjk, hki, hkl, hkr⟩)
      left; omega
    · have := (runHighs_spec (layout c).size (layout c).placements).2.2 i h3 j r hj hloc
        ⟨k, hik, hkj, hkl, hkr⟩
      right; omega
  · rw [hcov]
    unfold byteCover
    rcases hk with ⟨hjk, hki⟩ | ⟨hik, hkj⟩
    · have := location_end_before (layout c).size _ hpw hal i j k hi hj hkl hjk hki hkr r hloc
      left; exact this
    · have := location_start_after (layout c).size _ hpw hal i j k hi hj hkl hik hkj hkr r hloc
      right
      unfold Placement.stop at this
      unfold bytesOfBits at this ⊢
      dsimp only
      omega

end LeanCFrontend.Layout
