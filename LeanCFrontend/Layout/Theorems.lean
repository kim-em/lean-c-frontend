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
  reads and writes) contains the field, lies within the composite, and
  does not touch the bytes of any other memory location:
  `bitFieldUnit_contains`, `bitFieldUnit_within`, `bitFieldUnit_disjoint`.
* **A flexible array member is at the end, with the size rounded as the ABI
  requires:** `layout_flexible`.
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

/-- The storage unit recorded for a bit-field contains the field's bits. -/
theorem bitFieldUnit_contains (size : Nat) (others : List (Nat × Nat)) (f : FieldSpec)
    (start : Nat) :
    8 * (bitFieldUnit size others f start).1 ≤ start ∧
      start + f.bits ≤ 8 * ((bitFieldUnit size others f start).1 +
        (bitFieldUnit size others f start).2) := by
  unfold bitFieldUnit
  split
  · rename_i h
    unfold naturalUnitOk at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨_, hfit⟩, _⟩, _⟩ := h
    have h8 := unitStart_mod8 start f.natAlign
    have hle : naturalUnitStart f start ≤ start := Nat.div_mul_le_self _ _
    unfold naturalUnitStart at hfit hle ⊢
    dsimp only
    omega
  · unfold byteCover bytesOfBits
    dsimp only
    omega

/-- The storage unit lies within the composite, for a field within it. -/
theorem bitFieldUnit_within (size : Nat) (others : List (Nat × Nat)) (f : FieldSpec)
    (start : Nat) (h : start + f.bits ≤ 8 * size) :
    (bitFieldUnit size others f start).1 + (bitFieldUnit size others f start).2 ≤ size := by
  unfold bitFieldUnit
  split
  · rename_i h
    unfold naturalUnitOk at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2
  · unfold byteCover bytesOfBits
    dsimp only
    omega

/-- The storage unit does not touch a byte range of `others` whose bits are
disjoint from the field's: in particular, given the ranges of the other
memory locations (`otherLocations`), whose bits are disjoint from the
field's (`layout_struct_disjoint`), a volatile access to the unit touches
no other member. -/
theorem bitFieldUnit_disjoint (size : Nat) (others : List (Nat × Nat)) (f : FieldSpec)
    (start : Nat) :
    ∀ r ∈ others, (8 * r.2 ≤ start ∨ start + f.bits ≤ 8 * r.1) →
      bytesDisjoint (bitFieldUnit size others f start).1
        (bitFieldUnit size others f start).2 r.1 r.2 = true := by
  intro r hr hd
  unfold bitFieldUnit
  split
  · rename_i h
    unfold naturalUnitOk at h
    simp only [Bool.and_eq_true] at h
    exact List.all_eq_true.mp h.2 r hr
  · unfold byteCover bytesDisjoint bytesOfBits
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega

end LeanCFrontend.Layout
