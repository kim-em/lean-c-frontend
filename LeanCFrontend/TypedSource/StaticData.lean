/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.TypedSource.Resolve
import LeanCFrontend.Ast.TypeMemo

/-!
# Lowering static initialisers

An object with static storage keeps its initialiser in the typed source
tree as written (`Init`, in `Program.globalInits`), each scalar that
initialises a part of it with the value typing folded it to. Lowering
makes its `Ast.GlobalInit` (`StaticObjInit.lower`): the initialiser of
every element and member (`StaticInit.dense`) and the object's bytes
(`StaticInit.flatten`), from the layout facts of the program
(`StaticCtx`); in one pass over its items when no part of the object is
initialised twice (`Init.lowerDirect`), else from the initialiser
resolved (`Init.resolveStatic`). It evaluates nothing: the
values, and the pointer constants the bytes hold, are typing's. Typing uses
the same functions for the values of `constexpr` objects, which it reads.
-/

namespace LeanCFrontend.TypedSource

open Ast (CType QualType Composite EnumInfo DataItem)

/-- What lowering a static initialiser reads: the target and the tables of
the program (typing's own while it types, `Elab.State.staticCtx`). -/
structure StaticCtx where
  target : Target
  composites : Array Composite
  enums : Array EnumInfo
  /-- A memo of the array types (`TypeMemo.ChainMemo`), which only makes
  `layout` faster. -/
  chains : Squash Ast.TypeMemo.ChainMemo := Squash.mk .empty

/-- The type below a chain of arrays (`ChainInfo.leaf`) is no larger than
the type. -/
theorem sizeOf_chainInfo_leaf (c : CType) : sizeOf (Ast.TypeMemo.chainInfo c).leaf ≤ sizeOf c := by
  fun_induction Ast.TypeMemo.chainInfo c with
  | case1 t q w len ih =>
    simp only [Ast.TypeMemo.ChainInfo.step]
    split <;> simp <;> omega
  | case2 => simp

/-- The type below an array of fixed length, through the memo, is smaller
than it: `layoutWith` terminates. -/
theorem sizeOf_chainOf_leaf_lt (chains : Squash Ast.TypeMemo.ChainMemo) (e : QualType) (n : Nat) :
    sizeOf (Ast.TypeMemo.chainOf chains (.array e (.fixed n))).leaf < sizeOf (CType.array e (.fixed n)) := by
  rw [Ast.TypeMemo.chainOf_eq, Ast.TypeMemo.chainInfo_array]
  obtain ⟨t, q, w⟩ := e
  have := sizeOf_chainInfo_leaf t
  simp only [Ast.TypeMemo.ChainInfo.step, QualType.ty]
  simp
  omega

/-- Size and alignment of a complete object type, or `none` for incomplete
and function types, with the target `T`, the enumerations, the composites
and the memo of array types `chains` (which only makes it faster):
`StaticCtx.layout`, and `Elab.typeLayout` while typing. -/
def layoutWith (T : Target) (enums : Array EnumInfo) (composites : Array Composite)
    (chains : Squash Ast.TypeMemo.ChainMemo) : CType → Option ScalarLayout
  | .void => none
  | .int k => some (T.intLayout k)
  | .enum id =>
    match enums[id]? with
    | some e => if e.complete then some (T.intLayout e.compatible) else none
    | none => none
  | .float k => some (T.floatLayout k)
  | .complex k => some (T.complexLayout k)
  | .pointer _ | .nullptr => some T.pointer
  -- An element type's alignment includes that of an aligned typedef
  -- (`Quals.align`); the size is a multiple of it (`checkArrayElement`).
  -- That is, over a chain of arrays of fixed length, the product of the
  -- lengths times the size of the type below them, and the largest of
  -- the alignments; through the memo of the array types formed
  -- (`Elab.State.chains`), which has them in constant time, not in time
  -- proportional to the chain (issue #239).
  | c@(.array e (.fixed n)) =>
    -- (`c` itself, not a copy: the memo is keyed by the node's address.)
    let i := Ast.TypeMemo.chainOf chains c
    have := sizeOf_chainOf_leaf_lt chains e n
    (layoutWith T enums composites chains i.leaf).map fun l => ⟨i.mult * l.size, max l.align i.align⟩
  -- A variable length array has no constant size (`vmTypeAlign?`).
  | .array _ _ => none
  | .function _ => none
  | .composite id =>
    match composites[id]? with
    | some c => if c.complete then some ⟨c.size, c.align⟩ else none
    | none => none
  -- An atomic type formed while its base was incomplete has the base's
  -- layout (`makeAtomic`).
  | .atomic b 0 0 => layoutWith T enums composites chains b
  | .atomic _ size align => some ⟨size, align⟩
termination_by c => sizeOf c

/-- `layoutWith` of the context's facts. -/
@[inline] def StaticCtx.layout (s : StaticCtx) (t : CType) : Option ScalarLayout :=
  layoutWith s.target s.enums s.composites s.chains t

/-- The element type and length of an array of fixed length. -/
def arrayElem (t : QualType) : Option (QualType × Nat) :=
  match t.ty.nonAtomic with
  | .array e (.fixed n) => some (e, n)
  | _ => none

/-- The structure with a flexible array member `E m[]` (C11 6.7.2.1p18)
that `t` is: its composite, the member's index and `E`. -/
def flexibleMember? (composites : Array Composite) (t : QualType) : Option (Nat × Nat × QualType) :=
  match t.ty with
  | .composite c =>
    match composites[c]? with
    | some C =>
      if C.isUnion || !C.complete || !C.hasFlexibleArray || C.members.isEmpty then none
      else
        let i := C.members.size - 1
        let m := C.members[i]!
        match m.bitField, m.type.ty with
        | none, .array e .incomplete => some (c, i, e)
        | _, _ => none
    | none => none
  | _ => none

/-- The most elements an initialised array may have: the typed form of a
static initialiser and the steps of an automatic one list every element,
so typing gives a larger array a resource-limit diagnostic instead; and
the length a flexible array member has while typing resolves a static
initialiser, as lowering does (`Elab.State.initFlex`). -/
def maxInitElements : Nat := 2 ^ 24

/-- The composites with the flexible array member of the structure `t`
given `n` elements (`flexibleMember?`), as the initialiser of an object of
type `t` that gives them sees it (GCC's static initialisation of a flexible
array member, #214). -/
def withFlexCount (composites : Array Composite) (t : QualType) (n : Nat) : Array Composite :=
  match flexibleMember? composites t with
  | some (c, i, e) =>
    composites.modify c fun C => { C with members := C.members.modify i fun m =>
      { m with type := .mk (.array e (.fixed n)) m.type.quals m.type.written } }
  | none => composites

/-- An entry of an array initialiser is smaller than it. -/
theorem sizeOf_entry_lt {entries : Array (Nat × Nat × StaticInit)} {lo hi : Nat} {sub : StaticInit}
    (h : (lo, hi, sub) ∈ entries) : sizeOf sub < sizeOf entries := by
  have := Array.sizeOf_lt_of_mem h
  simp at this
  omega

/-- The initialiser of every element and member of an object of type `t`
(`Ast.StaticInit`): each array with every element, a character array's
code units as far as it has room for them (the terminating null is stored
only if there is room, 6.7.9p14), and each scalar its value. -/
def StaticInit.dense (s : StaticCtx) (t : QualType) : StaticInit → Ast.StaticInit
  | .zero => .zero
  | .scalar _ v _ => .scalar v
  | .string units =>
    match arrayElem t with
    | some (_, n) => .string (units.extract 0 n)
    | none => .string units
  | .array entries =>
    match arrayElem t with
    | some (et, n) => Id.run do
      if entries.isEmpty then return .zero
      let mut out := Array.replicate n Ast.StaticInit.zero
      for ⟨(lo, hi, sub), h⟩ in entries.attach do
        have := sizeOf_entry_lt h
        let si := sub.dense s et
        for k in [lo:hi + 1] do out := out.set! k si
      return .array out
    | none => .zero
  | .struct members =>
    match t.ty.nonAtomic with
    | .composite c =>
      let ms := (s.composites[c]?.map (·.members)).getD #[]
      .struct ((members.attach.zip ms).map fun (⟨m, h⟩, mem) =>
        have := Array.sizeOf_lt_of_mem h
        m.dense s mem.type)
    | _ => .zero
  | .union idx v =>
    match t.ty.nonAtomic with
    | .composite c =>
      match s.composites[c]?.bind (·.members[idx]?) with
      | some mem => .union idx (v.dense s mem.type)
      | none => .zero
    | _ => .zero
termination_by si => sizeOf si

/-! ## Flattening -/

/-- A piece of static data at a byte offset. -/
inductive Piece where
  | int (width : Nat) (value : Nat)
  | f32 (bits : BitVec 32)
  | f64 (bits : BitVec 64)
  | f80 (bits : BitVec 80)
  | f128 (bits : BitVec 128)
  | addr (symbol : String) (offset : Int)
  | label (fn label : String)
  deriving Inhabited

structure FlatState where
  pieces : Array (Nat × Piece) := #[]
  /-- Bytes of bit-field storage units, by offset. -/
  bitBytes : Std.HashMap Nat Nat := {}

/-- The unsigned representation of `v` in `w` bits. -/
def toBits (w : Nat) (v : Int) : Nat := (v % ((2 ^ w : Nat) : Int)).toNat

/-- The truth of a pointer constant converted to `_Bool` (the address of
an object or a label is not null: typing refuses one that may be, and
gives the value of one that a later declaration makes an undefined weak
symbol, `Elab.foldWeakInit`). -/
def PtrConst.truth : PtrConst → Nat
  | .int v => if v == 0 then 0 else 1
  | .addr .. | .label .. => 1

/-- The value of a scalar `v` (with its pointer constant `p`) stored in a
bit-field: an integer constant, or the truth of a pointer converted to
`_Bool`. -/
def bitFieldValue (v : Ast.Expr) (p : Option PtrConst) : Option Int :=
  match v.node with
  | .intConst x => some x
  | .conv .toBool .. => p.map (·.truth)
  | _ => none

/-- The address a bit-field with the layout `bf` holds for a scalar `v`
(with its pointer constant `p`): a pointer constant converted to an
integer, an address or a label, in a bit-field as wide as a pointer that
starts at a byte (typing keeps one aligned as a pointer, as GCC does). -/
def bitFieldAddr (s : StaticCtx) (bf : Ast.BitFieldLayout) (v : Ast.Expr) (p : Option PtrConst) :
    Option Piece :=
  if bf.width == 8 * s.target.pointer.size && bf.bitPos % 8 == 0 then
    match v.node, p with
    | .conv .pointerToInt .., some (.addr sym o) => some (.addr sym o)
    | .conv .pointerToInt .., some (.label f l) => some (.label f l)
    | _, _ => none
  else none

/-- The pieces of a scalar of type `t` at offset `off`, with the value `v`
and pointer constant `p`, onto `st` (`flattenInto`). -/
def flattenScalar (s : StaticCtx) (t : QualType) (off : Nat) (v : Ast.Expr) (p : Option PtrConst)
    (st : FlatState) : FlatState :=
  let size := ((s.layout t.ty.nonAtomic).map (·.size)).getD 0
  let push (p : Piece) := { st with pieces := st.pieces.push (off, p) }
  -- An integer wider than 8 bytes (`__int128`) is stored as 8-byte
  -- items, least significant first, as `DataItem.int` has at most 8.
  let pushInt (bits : Nat) : FlatState := Id.run do
    if size ≤ 8 then return push (.int size bits)
    let mut st := st
    for i in [0:(size + 7) / 8] do
      st := { st with pieces := st.pieces.push (off + 8 * i, .int 8 (bits / 2 ^ (64 * i) % 2 ^ 64)) }
    return st
  match v.node, t.ty.nonAtomic with
  | .intConst v, _ => pushInt (toBits (8 * size) v)
  | .floatConst (.binary32 b), .float _ => push (.f32 b)
  | .floatConst (.binary64 b), .float _ => push (.f64 b)
  | .floatConst (.x87Extended b), .float _ => push (.f80 b)
  | .floatConst (.binary128 b), .float _ => push (.f128 b)
  | .complexConst (.binary32 re) (.binary32 im), .complex _ =>
    let st := push (.f32 re)
    { st with pieces := st.pieces.push (off + 4, .f32 im) }
  | .complexConst (.binary64 re) (.binary64 im), .complex _ =>
    let st := push (.f64 re)
    { st with pieces := st.pieces.push (off + 8, .f64 im) }
  | _, _ =>
    match v.node, p with
    | .conv .toBool .., some p => pushInt p.truth
    | .conv .toBool .., none => st
    | _, some (.int x) => pushInt (toBits (8 * size) x)
    | _, some (.addr sym o) => push (.addr sym o)
    | _, some (.label f l) => push (.label f l)
    | _, none => st

def flattenInto (s : StaticCtx) (t : QualType) (off : Nat) (si : StaticInit)
    (st : FlatState) : FlatState :=
  match si with
  | .zero => st
  | .scalar _ v p => flattenScalar s t off v p st
  | .string units =>
    match arrayElem t with
    | some (et, n) =>
      let es := ((s.layout et.ty).map (·.size)).getD 1
      Id.run do
        let mut st := st
        for h : i in [0:min n units.size] do
          st := { st with pieces := st.pieces.push (off + i * es, .int es (toBits (8 * es) units[i]!)) }
        return st
    | none => st
  | .array entries =>
    match arrayElem t with
    | some (et, _) =>
      let es := ((s.layout et.ty).map (·.size)).getD 0
      Id.run do
        let mut st := st
        for ⟨(lo, hi, sub), h⟩ in entries.attach do
          have := sizeOf_entry_lt h
          for i in [lo:hi + 1] do
            st := flattenInto s et (off + i * es) sub st
        return st
    | none => st
  | .struct members =>
    match t.ty.nonAtomic with
    | .composite c =>
      let ms := (s.composites[c]?.map (·.members)).getD #[]
      Id.run do
        let mut st := st
        for h : i in [0:min ms.size members.size] do
          let m := ms[i]!
          have hi : i < members.size := Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _)
          have := Array.sizeOf_getElem members i hi
          match m.bitField, members[i] with
          | some bf, .scalar _ v p =>
            if let some x := bitFieldValue v p then
              st := writeBits st (off + bf.unitOffset) bf.bitPos bf.width (toBits bf.width x)
            else if let some q := bitFieldAddr s bf v p then
              st := { st with pieces := st.pieces.push (off + bf.unitOffset + bf.bitPos / 8, q) }
          | some _, _ => pure ()
          | none, _ => st := flattenInto s m.type (off + m.offset) members[i] st
        return st
    | _ => st
  | .union idx v =>
    match t.ty.nonAtomic with
    | .composite c =>
      match s.composites[c]?.bind (·.members[idx]?) with
      | some m =>
        match m.bitField, v with
        | some bf, .scalar _ x p =>
          match bitFieldValue x p, bitFieldAddr s bf x p with
          | some y, _ => writeBits st (off + bf.unitOffset) bf.bitPos bf.width (toBits bf.width y)
          | none, some q => { st with pieces := st.pieces.push (off + bf.unitOffset + bf.bitPos / 8, q) }
          | none, none => st
        | _, w => flattenInto s m.type (off + m.offset) w st
      | none => st
    | _ => st
termination_by sizeOf si
where
  /-- Or `value` (of `width` bits) into the bytes from `base`, at bit
  `pos`, little-endian. -/
  writeBits (st : FlatState) (base pos width value : Nat) : FlatState := Id.run do
    let mut st := st
    for i in [0:width] do
      if value / 2 ^ i % 2 == 1 then
        let bit := pos + i
        let b := base + bit / 8
        let old := st.bitBytes.getD b 0
        st := { st with bitBytes := st.bitBytes.insert b (old ||| (2 ^ (bit % 8))) }
    return st

/-- Append a zero run, merging it with a preceding one. -/
def pushZeros (out : Array DataItem) (n : Nat) : Array DataItem :=
  if n == 0 then out
  else match out.back? with
    | some (.zeros m) => out.pop.push (.zeros (m + n))
    | _ => out.push (.zeros n)

/-- The bytes of an object of `size` bytes whose pieces are `st`
(`flattenInto`): items in offset order covering the object exactly,
padding as zeros, adjacent zero runs merged; and whether two pieces start
at the same offset (of which the first in offset order is kept). -/
def FlatState.finish (s : StaticCtx) (st : FlatState) (size : Nat) : Array DataItem × Bool := Id.run do
  let mut pieces := st.pieces
  for (b, v) in st.bitBytes.toList do
    pieces := pieces.push (b, .int 1 v)
  -- In offset order, those at one offset in the order they were made:
  -- as they are, if they are in order (as `flattenInto` makes them, but
  -- for the bit-fields), or by their offsets and indices, which the sort
  -- compares without reading the pieces.
  let n := pieces.size
  let inOrder := Id.run do
    for h : i in [1:n] do
      if (pieces[i]?.map (·.1)).getD 0 < (pieces[i - 1]?.map (·.1)).getD 0 then return false
    return true
  let sorted := if inOrder then pieces else
    ((pieces.mapIdx fun i (o, _) => o * n + i).qsort (· < ·)).map fun k => pieces[k % n]!
  let mut out : Array DataItem := #[]
  let mut pos := 0
  let mut prev : Option Nat := none
  let mut dup := false
  for (o, p) in sorted do
    if prev == some o then dup := true
    prev := some o
    if o < pos then continue
    out := pushZeros out (o - pos)
    let (item, w) : DataItem × Nat := match p with
      | .int w v => (if v == 0 then .zeros w else .int w v, w)
      | .f32 b => (if b == 0 then .zeros 4 else .float32 b, 4)
      | .f64 b => (if b == 0 then .zeros 8 else .float64 b, 8)
      -- The x87 pattern's 10 bytes and the 6 of padding.
      | .f80 b => (if b == 0 then .zeros 16 else .float80 b, 16)
      | .f128 b => (if b == 0 then .zeros 16 else .float128 b, 16)
      | .addr sym off => (.addr sym off, s.target.pointer.size)
      | .label f l => (.labelAddr f l, s.target.pointer.size)
    out := match item with
      | .zeros n => pushZeros out n
      | it => out.push it
    pos := o + w
  if pos < size then out := pushZeros out (size - pos)
  return (out, dup)

/-- The bytes of an object of type `t` and `size` bytes with the static
initialiser `si` (`Ast.GlobalInit.flat`, `FlatState.finish`). -/
def StaticInit.flatten (s : StaticCtx) (t : QualType) (size : Nat) (si : StaticInit) : Array DataItem :=
  (FlatState.finish s (flattenInto s t 0 si {}) size).1

/-- Whether `flattenInto` stores the bytes of a scalar with the value `v`
of type `t` from the value itself: an integer constant, or a floating or
complex constant of `t`'s format. Any other value is an address constant
(or a pointer converted to an integer or `_Bool`), whose bytes are its
pointer constant. -/
def storesValue (v : Ast.Expr) (t : CType) : Bool :=
  match v.node, t.nonAtomic with
  | .intConst _, _ => true
  | .floatConst _, .float _ => true
  | .complexConst (.binary32 _) (.binary32 _), .complex _
  | .complexConst (.binary64 _) (.binary64 _), .complex _ => true
  | _, _ => false

/-- Why `si` is not an initialiser of an object of type `t`, which typing
builds, if it is not (`StaticObjInit.lower`): the shape of each part is
that of its type, an array's ranges are disjoint, in increasing order and
within its bounds, a structure has an initialiser per member and a union
names one of its members, and a scalar whose bytes are a pointer constant
has one. `dense` and `flatten` read such an initialiser alone: on any
other, they would disagree, or write outside the object. -/
def StaticInit.check (s : StaticCtx) (t : QualType) : StaticInit → Except String Unit
  | .zero => pure ()
  | .scalar _ v p => scalar t.ty v p
  | .string _ =>
    match arrayElem t with
    | some _ => pure ()
    | none => throw "a string initialises an object that is not an array"
  | .array entries =>
    match arrayElem t with
    | some (et, n) => do
      let mut next := 0
      for ⟨(lo, hi, sub), h⟩ in entries.attach do
        have := sizeOf_entry_lt h
        unless next ≤ lo && lo ≤ hi && hi < n do
          throw s!"the range {lo}..{hi} of an array of {n} elements is out of bounds or out of order"
        next := hi + 1
        sub.check s et
    | none => throw "an array initialiser initialises an object that is not an array"
  | .struct members =>
    match composite? t with
    | some C =>
      if C.isUnion then throw "a structure initialiser initialises a union"
      else if members.size != C.members.size then
        throw s!"a structure initialiser has {members.size} members, not {C.members.size}"
      else
        members.size.forM fun i h => do
          let m := C.members[i]!
          have := Array.sizeOf_getElem members i h
          member m members[i]
    | none => throw "a structure initialiser initialises an object that is not a structure"
  | .union idx v =>
    match composite? t with
    | some C =>
      if !C.isUnion then throw "a union initialiser initialises a structure"
      else match C.members[idx]? with
        | some m => member m v
        | none => throw s!"a union initialiser names member {idx} of {C.members.size}"
    | none => throw "a union initialiser initialises an object that is not a union"
termination_by si => 2 * sizeOf si
where
  /-- The initialiser of the member `m`: of a bit-field, a value
  `bitFieldValue` or `bitFieldAddr` reads. -/
  member (m : Ast.Member) : StaticInit → Except String Unit
    | .zero => pure ()
    | si@(.scalar _ v p) =>
      match m.bitField with
      | some bf =>
        match bitFieldValue v p, bitFieldAddr s bf v p with
        | some _, _ | none, some _ => pure ()
        | none, none => throw s!"the bit-field '{m.name.getD ""}' has a value that is not an integer constant, nor an address it can hold"
      | none => si.check s m.type
    | si =>
      match m.bitField with
      | some _ => throw s!"the bit-field '{m.name.getD ""}' has an aggregate initialiser"
      | none => si.check s m.type
  termination_by si => 2 * sizeOf si + 1
  composite? (t : QualType) : Option Composite :=
    match t.ty.nonAtomic with
    | .composite c => s.composites[c]?
    | _ => none
  scalar (t : CType) (v : Ast.Expr) (p : Option PtrConst) : Except String Unit :=
    match t.nonAtomic with
    | .array .. | .composite _ => throw "a scalar initialises an aggregate"
    | _ =>
      if storesValue v t || p.isSome then pure ()
      else throw "a scalar whose value is an address constant has no pointer constant"

/-! ## Lowering in one pass

An initialiser none of whose parts a later item overrides in part (the
common case: typing marks the items later ones override entirely,
`InitItem.leftOut`, which are left out) is lowered in one pass over its
items, in list order: each live item's leaves are placed at the
subobject its path names, straight into the typed form
(`Ast.StaticInit`, with every element) and the bytes (`flattenInto`), as
resolving it (`Init.resolveStatic`) then `StaticInit.dense` and
`StaticInit.flatten` would. A part that a live item initialises and a
later one initialises again (a GNU range a later designator splits, a
string literal into which one designates, a union whose member changes),
or a leaf typing did not fold, stops it (`none`): lowering then resolves
the initialiser. -/

/-- The resolved leaf (`StaticInit`) of a leaf of an initialiser as
written: empty braces, a folded scalar or a string literal. -/
def Init.staticLeaf? : Init → Option StaticInit
  | .none | .empty .. => some .zero
  | .scalar e v p _ => some (.scalar e v p)
  | .string _ us _ => some (.string us)
  | _ => Option.none

/-- The typed form a list starts from for an object of type `t`
(`InitCtx.empty`, `StaticInit.dense`): a structure has its members, each
not initialised. -/
def StaticCtx.emptyDense (s : StaticCtx) (t : QualType) : Ast.StaticInit :=
  match t.ty.nonAtomic with
  | .composite c =>
    match s.composites[c]? with
    | some C => if C.isUnion then .zero else .struct (Array.replicate C.members.size .zero)
    | none => .zero
  | _ => .zero

/-- `init` placed at the bit-field with the layout `bf` of a structure or
union at offset `off`, not yet initialised (`StaticInit.check.member`,
`flattenInto`). -/
def directBitField (s : StaticCtx) (bf : Ast.BitFieldLayout) (off : Nat) (init : Init) (st : FlatState) :
    Option (Ast.StaticInit × FlatState) :=
  match init with
  | .none | .empty .. => some (.zero, st)
  | .scalar _ v p _ =>
    match bitFieldValue v p, bitFieldAddr s bf v p with
    | some y, _ => some (.scalar v, flattenInto.writeBits st (off + bf.unitOffset) bf.bitPos bf.width (toBits bf.width y))
    | none, some q => some (.scalar v, { st with pieces := st.pieces.push (off + bf.unitOffset + bf.bitPos / 8, q) })
    | none, none => none
  | _ => none

mutual
/-- Place `init` at the subobject `path` names, from its step `d`, of the
object of type `t` at offset `off`, whose typed form so far is `out`, and
whose pieces so far are `st`: `none` if a part of it is initialised
already, or `init` is not one typing builds. -/
def directPlace (s : StaticCtx) (t : QualType) (off : Nat) (out : Ast.StaticInit)
    (path : Array (Nat × Nat)) (d : Nat) (init : Init) (st : FlatState) :
    Option (Ast.StaticInit × FlatState) :=
  if h : d < path.size then
    let (lo, hi) := path[d]
    match t.ty.nonAtomic with
    | .array e (.fixed n) => do
      guard (lo ≤ hi && hi < n)
      let esz := ((s.layout e.ty).map (·.size)).getD 0
      let mut es ← match out with
        | .zero => some (Array.replicate n Ast.StaticInit.zero)
        | .array es => if es.size == n then some es else none
        | _ => none
      if lo == hi then
        -- (One element, the common case, without the loop.)
        let x := es[lo]!
        let (x, st) ← directPlace s e (off + lo * esz) x path (d + 1) init st
        return (.array ((es.set! lo .zero).set! lo x), st)
      let mut st := st
      for k in [lo:hi + 1] do
        let x := es[k]!
        es := es.set! k .zero
        let (x, st') ← directPlace s e (off + k * esz) x path (d + 1) init st
        es := es.set! k x
        st := st'
      return (.array es, st)
    | .composite c => do
      let C ← s.composites[c]?
      let m ← C.members[lo]?
      guard (lo == hi)
      if C.isUnion then
        let cur ← match out with
          | .zero => some .zero
          | .union j x => if j == lo then some x else none
          | _ => none
        let (x, st) ← match m.bitField with
          | some bf => if d + 1 == path.size && cur matches .zero then directBitField s bf off init st else none
          | none => directPlace s m.type (off + m.offset) cur path (d + 1) init st
        return (.union lo x, st)
      else
        let ms ← match out with
          | .zero => some (Array.replicate C.members.size Ast.StaticInit.zero)
          | .struct ms => if ms.size == C.members.size then some ms else none
          | _ => none
        let x := ms[lo]!
        let ms := ms.set! lo .zero
        let (x, st) ← match m.bitField with
          | some bf => if d + 1 == path.size && x matches .zero then directBitField s bf off init st else none
          | none => directPlace s m.type (off + m.offset) x path (d + 1) init st
        return (.struct (ms.set! lo x), st)
    | _ => none
  else
    match out, init with
    | .zero, .list items _ _ => directItems s t off none (s.emptyDense t) items st
    -- (A compound literal as the initialiser: its list.)
    | .zero, .compound _ _ _ i => directPlace s t off .zero path d i st
    -- (A scalar, the common case, as `StaticInit.check`, `dense` and
    -- `flattenInto` take it.)
    | .zero, .scalar _ v p _ =>
      match t.ty.nonAtomic with
      | .array .. | .composite _ => none
      | _ => if storesValue v t.ty || p.isSome then some (.scalar v, flattenScalar s t off v p st) else none
    | .zero, i => do
      let si ← i.staticLeaf?
      guard (si.check s t matches .ok _)
      return (si.dense s t, flattenInto s t off si st)
    | _, _ => none
termination_by (sizeOf init, path.size - d + 1)

/-- Place the items of a list, in order, at the object of type `t` at
offset `off` (`directPlace`), those later ones override entirely left out;
at the outermost list of an object whose structure ends with a flexible
array member (its index, `flex`), empty braces for the member too, which
override nothing (`Init.resolveStatic`). -/
def directItems (s : StaticCtx) (t : QualType) (off : Nat) (flex : Option Nat) (out : Ast.StaticInit)
    (items : Array InitItem) (st : FlatState) : Option (Ast.StaticInit × FlatState) :=
  items.attach.foldlM (init := (out, st)) fun (out, st) ⟨it, h⟩ =>
    match it, h with
    | .mk _ path init use _ _, h =>
      have : sizeOf init < sizeOf items := by
        have := Array.sizeOf_lt_of_mem h
        simp only [InitItem.mk.sizeOf_spec] at this
        omega
      let skip : Bool := use != .live || match init, flex with
        | .empty .., some m => path.size == 1 && path[0]!.1 == m
        | _, _ => false
      if skip then some (out, st) else directPlace s t off out path 0 init st
termination_by (sizeOf items, 0)
end

/-- The typed form and the pieces of the initialiser `init` of an object
of type `t`, lowered in one pass (`directPlace`), if no part of it is
initialised twice. -/
def Init.lowerDirect (s : StaticCtx) (t : QualType) (flex : Option Nat) (init : Init) :
    Option (Ast.StaticInit × FlatState) :=
  match init with
  | .list items _ _ => directItems s t 0 flex (s.emptyDense t) items {}
  | .compound _ _ _ i => Init.lowerDirect s t flex i
  | i => directPlace s t 0 .zero #[] 0 i {}

/-- The `Ast.GlobalInit` of an object of type `t` with the initialiser
`oi`: as the initialiser, resolved, lays it out, with a flexible array member of
`oi.flexCount` elements, whose extent is `sizeof` the structure plus
theirs (`Ast.GlobalInit.flexCount`): in one pass (`Init.lowerDirect`)
if it can be, else resolved, and so always without `direct` (for the
tests, which compare the two). An error says why `oi` is not an
initialiser typing builds (`Init.resolveStatic`, `Resolved.toStatic`,
`StaticInit.check`). -/
def StaticObjInit.lower (s : StaticCtx) (t : QualType) (oi : StaticObjInit) (direct : Bool := true) :
    Except String Ast.GlobalInit := do
  let s0 := s
  let size := ((s.layout t.ty).map (·.size)).getD 0
  let flex := (flexibleMember? s.composites t).map (·.2.1)
  let n := oi.flexCount
  let (s, size) ← if n == 0 then pure (s, size) else
    match flexibleMember? s.composites t with
    | some (_, _, e) =>
      pure ({ s with composites := withFlexCount s.composites t n },
        size + n * ((s.layout e.ty).map (·.size)).getD 0)
    | none => throw "an object with no flexible array member has a flexible array member's count"
  -- In one pass, with the flexible array member given its elements.
  if direct then
    if let some (typed, st) := oi.init.lowerDirect s t flex then
      let (flat, dup) := st.finish s size
      if !dup then
        return { typed, flat, freeFloat := oi.freeFloat, flexCount := n }
  -- Otherwise the initialiser as written, resolved (`Init.resolveStatic`)
  -- as typing resolved it, with the flexible array member as long as any
  -- initialiser may make it (`maxInitElements`), then given its elements.
  let resolving := match flexibleMember? s0.composites t with
    | some _ => withFlexCount s0.composites t maxInitElements
    | none => s0.composites
  let L : InitCtx := { composites := resolving, enums := s.enums, target := s.target }
  let si ← (← oi.init.resolveStatic L t flex).toStatic
  si.check s t
  return { typed := si.dense s t, flat := si.flatten s t size,
           freeFloat := oi.freeFloat, flexCount := n }

end LeanCFrontend.TypedSource
