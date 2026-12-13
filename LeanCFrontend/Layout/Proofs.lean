/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Layout

/-!
# Properties of the layout function

For every composite that `layout` lays out (PLAN.md, *Proofs: Layout*):

* ordinary members are aligned (`ordinary_aligned`), packed members to their
  explicit alignment (`packed_aligned`), explicitly aligned bit-fields too
  (`bitField_explicit_aligned`);
* a bit-field lies within one aligned unit of its declared type
  (`bitField_in_unit`), and a zero-width bit-field starts the next unit
  (`zeroWidth_aligned`, `zeroWidth_next_unit`);
* structure members do not overlap: their bit ranges are ordered and
  disjoint (`struct_disjoint`), which also covers bit-fields sharing a
  storage unit;
* a flexible array member is at the end, and the size is the end rounded up
  to the alignment (`flexible_at_end`, `flexible_size`);
* the size is a multiple of the alignment (`size_mod_align`), the alignment
  is the maximum of the member contributions and the alignment attribute
  (`align_ge_attr`, `align_ge_member`, `align_achieved`);
* every member lies within the size (`within_size`).

`LeanCFrontend.Layout.Theorems` restates these over the placements of
`layout c` for an arbitrary composite `c`.
-/

namespace LeanCFrontend.Layout

/-! ## Rounding -/

theorem roundUp_ge (n a : Nat) : n ≤ roundUp n a := by
  unfold roundUp
  split
  · exact Nat.le_refl n
  · rename_i h
    have ha : 0 < a := Nat.pos_of_ne_zero h
    have h1 := Nat.div_add_mod (n + a - 1) a
    have h2 := Nat.mod_lt (n + a - 1) ha
    have := Nat.mul_comm ((n + a - 1) / a) a
    omega

theorem roundUp_mod (n a : Nat) : roundUp n a % a = 0 ∨ a = 0 := by
  unfold roundUp
  split
  · exact .inr ‹_›
  · exact .inl (Nat.mul_mod_left _ _)

theorem roundUp_mod_pos (n a : Nat) (ha : 0 < a) : roundUp n a % a = 0 := by
  rcases roundUp_mod n a with h | h
  · exact h
  · omega

/-- `roundUp` gives the *smallest* multiple. -/
theorem roundUp_lt (n a : Nat) (ha : 0 < a) : roundUp n a < n + a := by
  unfold roundUp
  have : a ≠ 0 := by omega
  simp only [this, ite_false]
  have h1 := Nat.div_add_mod (n + a - 1) a
  have := Nat.mul_comm ((n + a - 1) / a) a
  omega

theorem roundUp_of_mod (n a : Nat) (h : n % a = 0) : roundUp n a = n := by
  unfold roundUp
  split
  · rfl
  · rename_i ha
    have ha' : 0 < a := Nat.pos_of_ne_zero ha
    have h1 := Nat.div_add_mod n a
    have h3 : (n + a - 1) / a = n / a := by
      have : n + a - 1 = (a - 1) + a * (n / a) := by omega
      rw [this, Nat.add_mul_div_left _ _ ha']
      have : (a - 1) / a = 0 := Nat.div_eq_of_lt (by omega)
      omega
    rw [h3, Nat.mul_comm]
    omega

theorem mod_of_mul_mod {n a : Nat} (h : n % (8 * a) = 0) : n % 8 = 0 := by
  have := Nat.mod_mul_right_mod n 8 a
  rw [h] at this
  omega

theorem bits_le_bytes (n : Nat) : n ≤ 8 * bytesOfBits n := by
  unfold bytesOfBits
  have h1 := Nat.div_add_mod (n + 7) 8
  have h2 := Nat.mod_lt (n + 7) (by decide : 0 < 8)
  omega

/-! ## Maxima -/

theorem foldl_max_ge_init {α} (g : α → Nat) (l : List α) (init : Nat) :
    init ≤ l.foldl (fun a f => max a (g f)) init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem foldl_max_ge_mem {α} (g : α → Nat) (l : List α) (init : Nat) (x : α) (hx : x ∈ l) :
    g x ≤ l.foldl (fun a f => max a (g f)) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst h
      exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge_init g ys _)
    · exact ih _ h

theorem foldl_max_achieved {α} (g : α → Nat) (l : List α) (init : Nat) :
    l.foldl (fun a f => max a (g f)) init = init ∨
      ∃ x ∈ l, l.foldl (fun a f => max a (g f)) init = g x := by
  induction l generalizing init with
  | nil => exact .inl rfl
  | cons y ys ih =>
    simp only [List.foldl]
    rcases ih (max init (g y)) with h | ⟨x, hx, h⟩
    · rw [h]
      rcases Nat.le_total init (g y) with hle | hle
      · exact .inr ⟨y, List.mem_cons_self .., Nat.max_eq_right hle⟩
      · exact .inl (Nat.max_eq_left hle)
    · exact .inr ⟨x, List.mem_cons_of_mem _ hx, h⟩

/-! ## Placing one member -/

theorem placeField_ge (packed : Bool) (pos : Nat) (f : FieldSpec) :
    pos ≤ placeField packed pos f := by
  unfold placeField
  split
  · exact roundUp_ge _ _
  · exact roundUp_ge _ _
  · rename_i w _
    have h1 := roundUp_ge pos f.bitStartAlign
    dsimp only
    split
    · exact h1
    · split
      · exact Nat.le_trans h1 (roundUp_ge _ _)
      · exact h1

/-- A property of every placement follows from the same property of
`placeField`. -/
theorem forall_mem_structPlacements (packed : Bool) (Q : FieldSpec → Nat → Prop)
    (hQ : ∀ pos f, Q f (placeField (f.isPacked packed) pos f)) :
    ∀ (fs : List FieldSpec) (pos : Nat), ∀ pl ∈ structPlacements packed pos fs, Q pl.spec pl.start := by
  intro fs
  induction fs with
  | nil => intro _ pl h; cases h
  | cons f fs ih =>
    intro pos pl h
    simp only [structPlacements] at h
    rcases List.mem_cons.mp h with h | h
    · subst h; exact hQ pos f
    · exact ih _ pl h

theorem structPlacements_specs (packed : Bool) (fs : List FieldSpec) (pos : Nat) :
    (structPlacements packed pos fs).map (·.spec) = fs := by
  induction fs generalizing pos with
  | nil => rfl
  | cons f fs ih => simp [structPlacements, ih]

theorem structPlacements_start_ge (packed : Bool) (fs : List FieldSpec) (pos : Nat) :
    ∀ pl ∈ structPlacements packed pos fs, pos ≤ pl.start := by
  induction fs generalizing pos with
  | nil => intro _ h; cases h
  | cons f fs ih =>
    intro pl h
    simp only [structPlacements] at h
    rcases List.mem_cons.mp h with h | h
    · subst h; exact placeField_ge _ _ _
    · have := ih _ pl h
      have := placeField_ge (f.isPacked packed) pos f
      omega

theorem structEnd_ge (packed : Bool) (fs : List FieldSpec) (pos : Nat) :
    pos ≤ structEnd packed pos fs := by
  induction fs generalizing pos with
  | nil => exact Nat.le_refl _
  | cons f fs ih =>
    have := ih (placeField (f.isPacked packed) pos f + f.bits)
    have := placeField_ge (f.isPacked packed) pos f
    simp only [structEnd]
    omega

theorem stop_le_structEnd (packed : Bool) (fs : List FieldSpec) (pos : Nat) :
    ∀ pl ∈ structPlacements packed pos fs, pl.stop ≤ structEnd packed pos fs := by
  induction fs generalizing pos with
  | nil => intro _ h; cases h
  | cons f fs ih =>
    intro pl h
    simp only [structPlacements] at h
    rcases List.mem_cons.mp h with h | h
    · subst h
      simp only [structEnd, Placement.stop]
      exact structEnd_ge _ _ _
    · simp only [structEnd]
      exact ih _ pl h

/-- Structure members occupy ordered, disjoint bit ranges. -/
theorem structPlacements_pairwise (packed : Bool) (fs : List FieldSpec) (pos : Nat) :
    (structPlacements packed pos fs).Pairwise (fun a b => a.stop ≤ b.start) := by
  induction fs generalizing pos with
  | nil => exact List.Pairwise.nil
  | cons f fs ih =>
    simp only [structPlacements]
    refine List.Pairwise.cons ?_ (ih _)
    intro pl h
    exact structPlacements_start_ge packed fs _ pl h

/-! ## Per-member properties -/

/-- An ordinary member of a non-packed structure is aligned to the larger
of its type's alignment and its explicit alignment. -/
theorem placeField_ordinary (pos : Nat) (f : FieldSpec) (hb : f.bitWidth = none)
    (ha : 0 < f.natAlign) :
    placeField false pos f % (8 * max f.natAlign f.explicitAlign) = 0 := by
  unfold placeField
  rw [hb]
  simp only [FieldSpec.effAlign, Bool.false_eq_true, ite_false]
  exact roundUp_mod_pos _ _ (by have := Nat.le_max_left f.natAlign f.explicitAlign; omega)

/-- An ordinary member of a packed structure is aligned to its explicit
alignment (1 when it has none). -/
theorem placeField_packed (pos : Nat) (f : FieldSpec) (hb : f.bitWidth = none)
    (ha : 0 < f.explicitAlign) :
    placeField true pos f % (8 * f.explicitAlign) = 0 := by
  unfold placeField
  rw [hb]
  simp only [FieldSpec.effAlign, ite_true]
  exact roundUp_mod_pos _ _ (by omega)

/-- A bit-field of a non-packed structure lies within one unit of its
declared type, aligned to the type's alignment. -/
theorem placeField_bitField (pos : Nat) (f : FieldSpec) (w : Nat) (hb : f.bitWidth = some w)
    (hw : 0 < w) (hws : w ≤ 8 * f.size) (ha : 0 < f.natAlign) :
    placeField false pos f % (8 * f.natAlign) + w ≤ 8 * f.size := by
  unfold placeField
  rw [hb]
  match w, hw with
  | w' + 1, _ =>
    simp only [Bool.false_eq_true, ite_false]
    split
    · rw [roundUp_mod_pos _ _ (by omega)]; omega
    · omega

/-- Explicit alignment on a bit-field is honoured, in packed structures too,
unless the bit-field is moved further to the next unit of its type, which
is then also a multiple of the explicit alignment when the explicit
alignment divides the type's. -/
theorem placeField_bitField_packed (pos : Nat) (f : FieldSpec) (w : Nat) (hb : f.bitWidth = some w)
    (hw : 0 < w) (hg : f.alignGiven = true) (ha : 0 < f.explicitAlign) :
    placeField true pos f % (8 * f.explicitAlign) = 0 := by
  unfold placeField
  rw [hb]
  match w, hw with
  | w' + 1, _ =>
    simp only [ite_true]
    have : f.bitStartAlign = 8 * f.explicitAlign := by
      simp [FieldSpec.bitStartAlign, hg]
    rw [this]
    exact roundUp_mod_pos _ _ (by omega)

/-- Without explicit alignment, a bit-field in a packed structure starts
exactly where the previous member ended. -/
theorem placeField_bitField_packed_next (pos : Nat) (f : FieldSpec) (w : Nat)
    (hb : f.bitWidth = some w) (hw : 0 < w) (hg : f.alignGiven = false) :
    placeField true pos f = pos := by
  unfold placeField
  rw [hb]
  match w, hw with
  | w' + 1, _ =>
    simp only [ite_true]
    have : f.bitStartAlign = 1 := by
      simp [FieldSpec.bitStartAlign, hg]
    rw [this]
    unfold roundUp; simp

/-- A zero-width bit-field moves to the next boundary of the larger of its
type's alignment and its explicit alignment. -/
theorem placeField_zeroWidth (packed : Bool) (pos : Nat) (f : FieldSpec)
    (hb : f.bitWidth = some 0) (ha : 0 < f.natAlign) :
    placeField packed pos f % (8 * f.zeroWidthAlign) = 0 ∧ pos ≤ placeField packed pos f ∧
      placeField packed pos f < pos + 8 * f.zeroWidthAlign := by
  have hp := placeField_ge packed pos f
  have hz : 0 < f.zeroWidthAlign := by
    have := Nat.le_max_left f.natAlign f.explicitAlign
    unfold FieldSpec.zeroWidthAlign; omega
  unfold placeField at *
  rw [hb] at *
  exact ⟨roundUp_mod_pos _ _ (by omega), hp, roundUp_lt _ _ (by omega)⟩

/-- When the explicit alignment and the type's alignment divide one another
(both are powers of two), a zero-width bit-field's boundary is also a
boundary of its type's alignment. -/
theorem zeroWidthAlign_dvd (f : FieldSpec) (ha : 0 < f.natAlign)
    (hd : f.explicitAlign ∣ f.natAlign ∨ f.natAlign ∣ f.explicitAlign) :
    f.natAlign ∣ f.zeroWidthAlign := by
  unfold FieldSpec.zeroWidthAlign
  by_cases hle : f.explicitAlign ≤ f.natAlign
  · rw [Nat.max_eq_left hle]; exact Nat.dvd_refl _
  · rw [Nat.max_eq_right (by omega)]
    rcases hd with hd | hd
    · exact absurd (Nat.le_of_dvd ha hd) hle
    · exact hd

/-- A member that is not packed in a structure that is not packed is placed
by the non-packed rules. -/
theorem isPacked_false (f : FieldSpec) (h : f.packed = false) : f.isPacked false = false := by
  simp [FieldSpec.isPacked, h]

/-- A member of a packed structure is packed. -/
theorem isPacked_true (f : FieldSpec) : f.isPacked true = true := by
  simp [FieldSpec.isPacked]

/-! ## Properties of `layout` -/

theorem ordinary_aligned (fs : List FieldSpec) (pos : Nat) :
    ∀ pl ∈ structPlacements false pos fs, pl.spec.bitWidth = none → pl.spec.packed = false →
      0 < pl.spec.natAlign → pl.start % (8 * max pl.spec.natAlign pl.spec.explicitAlign) = 0 :=
  forall_mem_structPlacements false
    (fun f s => f.bitWidth = none → f.packed = false → 0 < f.natAlign →
      s % (8 * max f.natAlign f.explicitAlign) = 0)
    (fun pos f hb hp ha => by rw [isPacked_false f hp]; exact placeField_ordinary pos f hb ha) fs pos

theorem packed_aligned (packed : Bool) (fs : List FieldSpec) (pos : Nat) :
    ∀ pl ∈ structPlacements packed pos fs, pl.spec.bitWidth = none →
      pl.spec.isPacked packed = true → 0 < pl.spec.explicitAlign →
      pl.start % (8 * pl.spec.explicitAlign) = 0 :=
  forall_mem_structPlacements packed
    (fun f s => f.bitWidth = none → f.isPacked packed = true → 0 < f.explicitAlign →
      s % (8 * f.explicitAlign) = 0)
    (fun pos f hb hp ha => by rw [hp]; exact placeField_packed pos f hb ha) fs pos

theorem bitField_in_unit (fs : List FieldSpec) (pos : Nat) :
    ∀ pl ∈ structPlacements false pos fs, ∀ w, pl.spec.bitWidth = some w → 0 < w →
      pl.spec.packed = false → w ≤ 8 * pl.spec.size → 0 < pl.spec.natAlign →
      pl.start % (8 * pl.spec.natAlign) + w ≤ 8 * pl.spec.size :=
  forall_mem_structPlacements false
    (fun f s => ∀ w, f.bitWidth = some w → 0 < w → f.packed = false → w ≤ 8 * f.size →
      0 < f.natAlign → s % (8 * f.natAlign) + w ≤ 8 * f.size)
    (fun pos f w hb hw hp hws ha => by
      rw [isPacked_false f hp]; exact placeField_bitField pos f w hb hw hws ha) fs pos

theorem bitField_explicit_aligned (packed : Bool) (fs : List FieldSpec) (pos : Nat) :
    ∀ pl ∈ structPlacements packed pos fs, ∀ w, pl.spec.bitWidth = some w → 0 < w →
      pl.spec.isPacked packed = true → pl.spec.alignGiven = true → 0 < pl.spec.explicitAlign →
      pl.start % (8 * pl.spec.explicitAlign) = 0 :=
  forall_mem_structPlacements packed
    (fun f s => ∀ w, f.bitWidth = some w → 0 < w → f.isPacked packed = true →
      f.alignGiven = true → 0 < f.explicitAlign → s % (8 * f.explicitAlign) = 0)
    (fun pos f w hb hw hp hg ha => by
      rw [hp]; exact placeField_bitField_packed pos f w hb hw hg ha) fs pos

theorem zeroWidth_aligned (packed : Bool) (fs : List FieldSpec) (pos : Nat) :
    ∀ pl ∈ structPlacements packed pos fs, pl.spec.bitWidth = some 0 → 0 < pl.spec.natAlign →
      pl.start % (8 * pl.spec.zeroWidthAlign) = 0 :=
  forall_mem_structPlacements packed
    (fun f s => f.bitWidth = some 0 → 0 < f.natAlign → s % (8 * f.zeroWidthAlign) = 0)
    (fun pos f hb ha => (placeField_zeroWidth _ pos f hb ha).1) fs pos

/-- The member after a zero-width bit-field starts no earlier than the
boundary the bit-field moved to. -/
theorem zeroWidth_next_unit (packed : Bool) (pre post : List FieldSpec) (z : FieldSpec)
    (pos : Nat) (hz : z.bitWidth = some 0) :
    ∀ pl ∈ structPlacements packed
        (placeField (z.isPacked packed) (structEnd packed pos pre) z + z.bits) post,
      placeField (z.isPacked packed) (structEnd packed pos pre) z ≤ pl.start := by
  intro pl h
  have := structPlacements_start_ge packed post _ pl h
  simp only [FieldSpec.bits, hz] at this
  omega

theorem struct_disjoint (packed : Bool) (fs : List FieldSpec) :
    (structPlacements packed 0 fs).Pairwise (fun a b => a.stop ≤ b.start) :=
  structPlacements_pairwise packed fs 0

theorem union_starts (c : CompositeSpec) (h : c.isUnion = true) :
    ∀ pl ∈ (layout c).placements, pl.start = 0 := by
  intro pl hpl
  simp only [layout, placements, h, ite_true, List.mem_map] at hpl
  obtain ⟨f, _, rfl⟩ := hpl
  rfl

theorem layout_specs (c : CompositeSpec) : (layout c).placements.map (·.spec) = c.fields := by
  simp only [layout, placements]
  split
  · simp [List.map_map, Function.comp_def]
  · exact structPlacements_specs _ _ _

theorem align_ge_attr (c : CompositeSpec) : c.alignAttr ≤ (layout c).align :=
  foldl_max_ge_init _ _ _

theorem align_ge_member (c : CompositeSpec) :
    ∀ f ∈ c.fields, f.alignContribution c.abi c.packed ≤ (layout c).align :=
  fun f hf => foldl_max_ge_mem _ _ _ f hf

/-- The alignment is the attribute's alignment or one member's
contribution: it is exactly their maximum. -/
theorem align_achieved (c : CompositeSpec) :
    (layout c).align = c.alignAttr ∨
      ∃ f ∈ c.fields, (layout c).align = f.alignContribution c.abi c.packed :=
  foldl_max_achieved _ _ _

theorem align_pos (c : CompositeSpec) (h : 0 < c.alignAttr) : 0 < (layout c).align :=
  Nat.lt_of_lt_of_le h (align_ge_attr c)

theorem size_mod_align (c : CompositeSpec) (h : 0 < c.alignAttr) :
    (layout c).size % (layout c).align = 0 :=
  roundUp_mod_pos _ _ (align_pos c h)

/-- The size is the *smallest* multiple of the alignment covering the
members. -/
theorem size_minimal (c : CompositeSpec) (h : 0 < c.alignAttr) :
    (layout c).size < bytesOfBits (coveredBits c) + (layout c).align :=
  roundUp_lt _ _ (align_pos c h)

theorem covered_le_size (c : CompositeSpec) : coveredBits c ≤ 8 * (layout c).size := by
  have h1 := bits_le_bytes (coveredBits c)
  have h2 := roundUp_ge (bytesOfBits (coveredBits c)) (compositeAlign c)
  simp only [layout]
  omega

theorem union_member_le (fs : List FieldSpec) :
    ∀ f ∈ fs, f.bits ≤ fs.foldl (fun m f => max m f.bits) 0 :=
  fun f hf => foldl_max_ge_mem (fun f => f.bits) fs 0 f hf

/-- Every member lies within the size. -/
theorem within_size (c : CompositeSpec) :
    ∀ pl ∈ (layout c).placements, pl.stop ≤ 8 * (layout c).size := by
  intro pl hpl
  have hc := covered_le_size c
  by_cases hu : c.isUnion = true
  · have hs := union_starts c hu pl hpl
    simp only [layout, placements, hu, ite_true, List.mem_map] at hpl
    obtain ⟨f, hf, rfl⟩ := hpl
    have := union_member_le c.fields f hf
    simp only [coveredBits, hu, ite_true] at hc
    simp only [Placement.stop]
    omega
  · have hu' : c.isUnion = false := by simpa using hu
    simp only [layout, placements, hu', Bool.false_eq_true, ite_false] at hpl
    have := stop_le_structEnd c.packed c.fields 0 pl hpl
    simp only [coveredBits, hu', Bool.false_eq_true, ite_false] at hc
    omega

/-! ## Flexible array members -/

theorem structEnd_append (packed : Bool) (pre post : List FieldSpec) (pos : Nat) :
    structEnd packed pos (pre ++ post) = structEnd packed (structEnd packed pos pre) post := by
  induction pre generalizing pos with
  | nil => rfl
  | cons f fs ih => exact ih _

theorem structPlacements_append (packed : Bool) (pre post : List FieldSpec) (pos : Nat) :
    structPlacements packed pos (pre ++ post) =
      structPlacements packed pos pre ++ structPlacements packed (structEnd packed pos pre) post := by
  induction pre generalizing pos with
  | nil => rfl
  | cons f fs ih => simp [structPlacements, structEnd, ih]

/-- A flexible array member (an ordinary member of size 0) placed last
starts after every other member. -/
theorem flexible_at_end (packed : Bool) (pre : List FieldSpec) (fam : FieldSpec) :
    ∀ pl ∈ structPlacements packed 0 pre,
      pl.stop ≤ placeField (fam.isPacked packed) (structEnd packed 0 pre) fam := by
  intro pl h
  have := stop_le_structEnd packed pre 0 pl h
  have := placeField_ge (fam.isPacked packed) (structEnd packed 0 pre) fam
  omega

/-- With a flexible array member last, the size of a structure is the
member's offset rounded up to the structure's alignment. -/
theorem flexible_size (c : CompositeSpec) (pre : List FieldSpec) (fam : FieldSpec)
    (hu : c.isUnion = false) (hf : c.fields = pre ++ [fam]) (hb : fam.bitWidth = none)
    (hs : fam.size = 0) :
    (layout c).size =
      roundUp (bytesOfBits (placeField (fam.isPacked c.packed) (structEnd c.packed 0 pre) fam))
        (layout c).align := by
  simp only [layout, coveredBits, hu, Bool.false_eq_true, ite_false, hf, structEnd_append]
  simp [structEnd, FieldSpec.bits, hb, hs]

end LeanCFrontend.Layout
