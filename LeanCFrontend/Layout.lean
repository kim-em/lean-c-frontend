/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/

/-!
# Structure and union layout

The layout rules of the System V AMD64 ABI §3.1.2 and of the AArch64
procedure call standard (AAPCS64), as GCC implements them, including
`__attribute__((packed))`, `aligned` and `_Alignas`. The two ABIs place
every member in the same way; they differ only in what unnamed bit-fields
contribute to the alignment of the composite (`LayoutAbi`).

The algorithm works in bits. Each member is described by a `FieldSpec`;
`layout` returns where each one starts, and the size and alignment of the
whole. `LeanCFrontend.Layout.Proofs` proves the properties PLAN.md lists.

Rules, for a structure:

* An ordinary member starts at the next multiple of its alignment: the
  maximum of its type's alignment and any explicit alignment, or, in a
  packed structure, the explicit alignment alone.
* A bit-field of width `w > 0` starts at the next bit, unless it would
  cross a boundary of a unit of its declared type (aligned to the type's
  alignment), in which case it starts at the next such boundary. In a
  packed structure it always starts at the next bit. Explicit alignment on
  a bit-field rounds its start up first.
* A zero-width bit-field moves the position to the next boundary of its
  explicit alignment, if any, and then to the next boundary of its declared
  type's alignment, packed or not.
* A flexible array member is an ordinary member of size 0.
* Named bit-fields of nonzero width contribute their type's alignment to
  the structure's alignment (in a packed structure, only explicit
  alignment). Under the System V ABI, unnamed and zero-width bit-fields
  contribute nothing. Under AAPCS64, an unnamed bit-field of nonzero width
  contributes like a named one, and a zero-width bit-field contributes its
  declared type's alignment and its explicit alignment, even in a packed
  structure.
* The alignment is the maximum of the contributions and of the alignment
  attribute of the composite. The size is the smallest multiple of the
  alignment that covers every member.

In a union, every member starts at offset 0.
-/

namespace LeanCFrontend.Layout

/-- The smallest multiple of `a` that is at least `n` (`n` itself when
`a = 0`). -/
def roundUp (n a : Nat) : Nat := if a = 0 then n else (n + a - 1) / a * a

/-- `⌈n / 8⌉`, the bytes needed to hold `n` bits. -/
def bytesOfBits (n : Nat) : Nat := (n + 7) / 8

/-- The layout rules of a target ABI, as far as they differ between the
targets: what unnamed bit-fields contribute to a composite's alignment. -/
inductive LayoutAbi where
  /-- System V AMD64 ABI §3.1.2: "unnamed bit-fields' types do not affect
  the alignment of a structure or union". -/
  | sysv
  /-- AAPCS64, as `aarch64-linux-gnu-gcc` implements it: the declared type
  of an unnamed bit-field counts like that of a named one, and a zero-width
  bit-field's declared type (and explicit alignment) counts even in a packed
  composite. -/
  | aapcs64
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- A member, as far as layout is concerned. -/
structure FieldSpec where
  /-- Size in bytes of the member's type (for a bit-field, of its declared
  type); 0 for a flexible array member. -/
  size : Nat
  /-- The alignment of the member's type (at least 1). -/
  natAlign : Nat
  /-- Explicit alignment from `aligned` or `_Alignas` (1 when none). -/
  explicitAlign : Nat := 1
  /-- Whether an explicit alignment was given at all. On a bit-field even
  `aligned(1)` matters: it starts the bit-field on a byte boundary. -/
  alignGiven : Bool := false
  /-- Whether the member has a `packed` attribute of its own. -/
  packed : Bool := false
  /-- The width, for a bit-field. -/
  bitWidth : Option Nat := none
  /-- Whether the member has a name (unnamed bit-fields do not). -/
  named : Bool := true
  deriving DecidableEq, Repr, Inhabited, BEq

structure CompositeSpec where
  isUnion : Bool
  packed : Bool
  /-- Alignment from an `aligned` attribute on the type (1 when none). -/
  alignAttr : Nat := 1
  fields : List FieldSpec
  /-- The target's rules. -/
  abi : LayoutAbi := .sysv
  deriving DecidableEq, Repr, Inhabited, BEq

namespace FieldSpec

/-- Whether the member is packed, in a structure that is (`packed`) or not. -/
def isPacked (packed : Bool) (f : FieldSpec) : Bool := packed || f.packed

/-- The alignment an ordinary member is placed at, given whether it is
packed. -/
def effAlign (packed : Bool) (f : FieldSpec) : Nat :=
  if packed then f.explicitAlign else max f.natAlign f.explicitAlign

/-- The number of bits the member occupies. -/
def bits (f : FieldSpec) : Nat :=
  match f.bitWidth with
  | none => 8 * f.size
  | some w => w

/-- The boundary, in bits, that a bit-field's start is rounded up to before
any other rule: its explicit alignment if one was given (even 1, which
means a byte boundary), and otherwise no rounding at all (a boundary of 1
bit). -/
def bitStartAlign (f : FieldSpec) : Nat :=
  if f.alignGiven then 8 * f.explicitAlign else 1

/-- The boundary, in bytes, that a zero-width bit-field moves the position
to. -/
def zeroWidthAlign (f : FieldSpec) : Nat := max f.natAlign f.explicitAlign

/-- What the member contributes to the alignment of the composite under the
rules `abi` (`packed` is whether the composite is packed). -/
def alignContribution (abi : LayoutAbi) (packed : Bool) (f : FieldSpec) : Nat :=
  match f.bitWidth with
  | none => f.effAlign (f.isPacked packed)
  | some w =>
    match abi with
    | .sysv => if f.named && w != 0 then f.effAlign (f.isPacked packed) else 1
    | .aapcs64 => if w == 0 then f.zeroWidthAlign else f.effAlign (f.isPacked packed)

end FieldSpec

/-- Where a structure member starts, in bits, when the previous members end
at bit `pos`; `packed` is whether the member is packed
(`FieldSpec.isPacked`). -/
def placeField (packed : Bool) (pos : Nat) (f : FieldSpec) : Nat :=
  match f.bitWidth with
  | none => roundUp pos (8 * f.effAlign packed)
  | some 0 => roundUp pos (8 * f.zeroWidthAlign)
  | some w =>
    let p := roundUp pos f.bitStartAlign
    if packed then p
    else if p % (8 * f.natAlign) + w > 8 * f.size then roundUp p (8 * f.natAlign) else p

/-- A member and its starting bit. -/
structure Placement where
  spec : FieldSpec
  start : Nat
  deriving DecidableEq, Repr, Inhabited, BEq

def Placement.stop (p : Placement) : Nat := p.start + p.spec.bits

/-- The placements of structure members, the first starting no earlier than
`pos`. -/
def structPlacements (packed : Bool) : Nat → List FieldSpec → List Placement
  | _, [] => []
  | pos, f :: fs =>
    let s := placeField (f.isPacked packed) pos f
    ⟨f, s⟩ :: structPlacements packed (s + f.bits) fs

/-- The bit position after the last structure member. -/
def structEnd (packed : Bool) : Nat → List FieldSpec → Nat
  | pos, [] => pos
  | pos, f :: fs => structEnd packed (placeField (f.isPacked packed) pos f + f.bits) fs

/-- The alignment of a composite. -/
def compositeAlign (c : CompositeSpec) : Nat :=
  c.fields.foldl (fun a f => max a (f.alignContribution c.abi c.packed)) c.alignAttr

/-- The bits covered by the members. -/
def coveredBits (c : CompositeSpec) : Nat :=
  if c.isUnion then c.fields.foldl (fun m f => max m f.bits) 0
  else structEnd c.packed 0 c.fields

/-- The placements of all members. -/
def placements (c : CompositeSpec) : List Placement :=
  if c.isUnion then c.fields.map fun f => ⟨f, 0⟩
  else structPlacements c.packed 0 c.fields

structure Result where
  placements : List Placement
  size : Nat
  align : Nat
  deriving Repr, Inhabited

/-- Lay out a structure or union. -/
def layout (c : CompositeSpec) : Result :=
  let align := compositeAlign c
  { placements := placements c,
    size := roundUp (bytesOfBits (coveredBits c)) align,
    align }

/-- The bytes `[start / 8, ⌈(start + w) / 8⌉)` that cover `w` bits from bit
`start`, as `(offset, size)`. -/
def byteCover (start w : Nat) : Nat × Nat :=
  (start / 8, bytesOfBits (start + w) - start / 8)

/-- Whether the byte ranges `[a, a + n)` and `[lo, hi)` are disjoint. -/
def bytesDisjoint (a n lo hi : Nat) : Bool := hi ≤ a || a + n ≤ lo

/-- The start, in bits, of the naturally aligned unit of a bit-field's
declared type that contains bit `start`. -/
def naturalUnitStart (f : FieldSpec) (start : Nat) : Nat :=
  start / (8 * f.natAlign) * (8 * f.natAlign)

/-- Whether a bit-field at bit `start` can use the naturally aligned unit of
its declared type as its storage unit: the unit contains the field, lies
within the composite, and is disjoint from every byte range in
`others`. -/
def naturalUnitOk (compositeSize : Nat) (others : List (Nat × Nat)) (f : FieldSpec)
    (start : Nat) : Bool :=
  let us := naturalUnitStart f start
  f.natAlign > 0 && start + f.bits ≤ us + 8 * f.size && us / 8 + f.size ≤ compositeSize &&
    others.all (fun r => bytesDisjoint (us / 8) f.size r.1 r.2)

/-- The storage unit of a bit-field placed at bit `start`, as
`(unitOffset, unitSize)` in bytes: the naturally aligned unit of its
declared type that contains it, when that unit lies within the composite
and is disjoint from every byte range in `others` (the bytes of the other
memory locations of the composite, C11 3.14); otherwise the bytes that
cover the field. A volatile access reads and writes exactly this unit, so
it never touches another member. -/
def bitFieldUnit (compositeSize : Nat) (others : List (Nat × Nat)) (f : FieldSpec)
    (start : Nat) : Nat × Nat :=
  if naturalUnitOk compositeSize others f start then (naturalUnitStart f start / 8, f.size)
  else byteCover start f.bits

/-- The run of adjacent bit-fields of nonzero width that placement `i`
belongs to, as the indices `[lo, hi)` (C11 3.14: such a run is one memory
location). -/
def bitFieldRun (pls : Array Placement) (i : Nat) : Nat × Nat := Id.run do
  let inRun (j : Nat) : Bool := match pls[j]? with
    | some p => match p.spec.bitWidth with
      | some w => w != 0
      | none => false
    | none => false
  let mut lo := i
  while lo > 0 && inRun (lo - 1) do lo := lo - 1
  let mut hi := i + 1
  while hi < pls.size && inRun hi do hi := hi + 1
  return (lo, hi)

/-- The byte ranges of the memory locations of a structure other than the
one bit-field `i` belongs to: each ordinary member (a member of size 0,
such as a flexible array member, extends to the end of the structure), and
the bytes covering each bit-field outside its run. Members of a union
share their storage, so for a union there are none. -/
def otherLocations (isUnion : Bool) (size : Nat) (pls : Array Placement) (i : Nat) :
    List (Nat × Nat) := Id.run do
  if isUnion then return []
  let (lo, hi) := bitFieldRun pls i
  let mut out := []
  for h : j in [0:pls.size] do
    if lo ≤ j && j < hi then continue
    let p := pls[j]
    match p.spec.bitWidth with
    | none =>
      let o := p.start / 8
      out := (o, if p.spec.size == 0 then max size o else o + p.spec.size) :: out
    | some 0 => pure ()
    | some w =>
      let (o, n) := byteCover p.start w
      out := (o, o + n) :: out
  return out

end LeanCFrontend.Layout
