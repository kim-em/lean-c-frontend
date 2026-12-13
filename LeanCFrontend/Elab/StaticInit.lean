/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Elab.Declare

/-!
# Resolved initialisers, constant folding and static data

An initialiser list is first resolved (designators and brace elision, in
`Elab/Body.lean`) into an `ITree` that follows the object's type. This file
turns an `ITree` into the AST's forms:

- for automatic objects, a designator-free sequence of `InitStep`s in
  layout order, with zero-filling explicit;
- for static and thread storage, a typed `StaticInit` whose scalars are
  folded constants or address constants, and the flattened `DataItem`
  list.

Arithmetic constant expressions are folded exactly: integers with the
target's wrap-around, floating values on rationals and rounded once.
-/

namespace LeanCFrontend.Elab

open LeanCFrontend.Ast (QualType CType Composite Member ExprNode ConvKind ArithKind ArithOp
  VarRef InitStep SubobjectStep StaticInit DataItem)

/-- An initialiser with designators and brace elision resolved. -/
inductive ITree where
  /-- Not explicitly initialised: zero for static storage, and zero for
  the remaining members of an initialised automatic aggregate. -/
  | none
  /-- A scalar, or a whole structure or union, already converted to the
  subobject's unqualified type. -/
  | expr (e : AExpr)
  /-- A character array initialised from a string literal's code units
  (including the terminating null, which may not fit). -/
  | string (units : Array Nat)
  /-- An array: the initialised elements, as disjoint inclusive ranges
  `(lo, hi, init)` in increasing order. Every element of a range has the
  same initialiser (a GNU range designator gives one); elements outside
  the ranges are not explicitly initialised. The tree is thus proportional
  to the initialiser, not to the array. -/
  | arr (entries : Array (Nat × Nat × ITree))
  /-- A structure, one entry per member. -/
  | struct (members : Array ITree)
  /-- A union with member `idx` initialised. -/
  | uni (idx : Nat) (t : ITree)
  deriving Inhabited

namespace ITree

def isNone : ITree → Bool
  | .none => true
  | _ => false

end ITree

/-! ## Side effects -/

/-- Whether evaluating an expression may have a side effect: an
assignment, increment, call, volatile access or statement expression. -/
partial def hasSideEffects (e : AExpr) : Bool :=
  e.ty.quals.volatile ||
  match e.node with
  | .var _ | .intConst _ | .floatConst _ | .stringLit _ => false
  | .conv _ x | .unary _ _ x | .logNot x | .deref x | .addrOf x | .member x _ _
  | .bitField x _ _ | .vaArg x => hasSideEffects x
  | .arith _ _ a b | .cmp _ _ a b | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b
  | .logOr a b | .comma a b => hasSideEffects a || hasSideEffects b
  | .cond c a b => hasSideEffects c || hasSideEffects a || hasSideEffects b
  | .assign .. | .compoundAssign .. | .ptrCompoundAssign .. | .incDec .. | .ptrIncDec ..
  | .call .. | .builtin .. | .stmtExpr .. => true
  | .compoundLit _ steps => steps.any fun
    | .store _ v => hasSideEffects v
    | _ => false

/-! ## Arithmetic constants -/

/-- A folded arithmetic value. -/
inductive CVal where
  | int (v : Int)
  /-- A floating value: the bit pattern in the given format. -/
  | flt (fmt : Float.Format) (bits : Nat)
  deriving Inhabited

/-- The exact value of a finite floating bit pattern. -/
def exactOf (fmt : Float.Format) (bits : Nat) : Option Float.Exact :=
  (Float.decode fmt bits).map (·.toExact)

/-- Whether a value is zero, for `!`, `&&`, `||`, `?:` and `_Bool`. -/
def CVal.isZero : CVal → Bool
  | .int v => v == 0
  | .flt fmt bits => bits % 2 ^ (fmt.width - 1) == 0

/-- Fold an arithmetic constant expression (C11 6.6p8): integer, floating
and character constants, `sizeof` and `_Alignof` results, and casts between
arithmetic types, combined by operators other than assignment, increment,
call and comma. -/
partial def evalArith (s : State) (e : AExpr) : CEval CVal := do
  let t := s.target
  let notC {α} (why : String) : CEval α := throw (.notConstant e.loc why)
  let fmtOf (ty : CType) : CEval (Option Float.Format) :=
    match ty with
    | .float fk => match floatFormatOf t fk with
      | some f => pure (some f)
      | none => notC "a long double value"
    | _ => pure none
  match e.node with
  | .intConst v => return .int v
  | .floatConst bits =>
    match ← fmtOf e.ty.ty with
    | some f => return .flt f bits
    | none => notC "a floating constant of non-floating type"
  | .conv .lvalue x =>
    match namedConstant s x, ← fmtOf e.ty.ty with
    | some (.scalar v), _ => evalArith s v
    | some .zero, some f => return .flt f 0
    | some .zero, none => if e.ty.ty.isInteger then return .int 0 else notC "an object's value"
    | _, _ => notC "an object's value"
  | .conv kind x =>
    if !(kind matches .intPromotion | .usualArith | .cast | .assign | .defaultArgPromotion | .toBool) then
      notC "a conversion that is not allowed in an arithmetic constant expression"
    if !x.ty.ty.isArithmetic then notC "a conversion from a non-arithmetic type"
    let v ← evalArith s x
    match intKindOf? s e.ty.ty, ← fmtOf e.ty.ty with
    | some k, _ =>
      if k == .bool then return .int (if v.isZero then 0 else 1)
      match v with
      | .int i => return .int (wrapTo t k i)
      | .flt fmt bits =>
        match Float.decode fmt bits with
        | none => notC "an infinite or NaN value converted to an integer"
        | some d =>
          let i := d.trunc
          if !fitsIn t k i then notC "a floating value that does not fit the integer type"
          return .int i
    | none, some f =>
      match v with
      | .int i => return .flt f (Float.ofInt f i)
      | .flt fmt bits =>
        if Float.isInf fmt bits then
          return .flt f (if Float.isNegative fmt bits then Float.negate f f.infBits else f.infBits)
        match exactOf fmt bits with
        | none => notC "a NaN value"
        | some x => return .flt f (Float.ofExact f x (Float.isNegative fmt bits)).bits
    | none, none => notC "a conversion to a non-arithmetic type"
  | .unary op kind x =>
    match ← evalArith s x, op with
    | .int v, .neg => return .int (← normArith kind (-v))
    | .int v, .bitNot => return .int (← normArith kind (-v - 1))
    | .flt f b, .neg => return .flt f (Float.negate f b)
    | .flt _ _, .bitNot => notC "~ on a floating value"
  | .logNot x => return .int (if (← evalArith s x).isZero then 1 else 0)
  | .arith op kind l r =>
    match ← evalArith s l, ← evalArith s r with
    | .int _, .int _ => return .int (← evalIntConst s e)
    | .flt f a, .flt _ b =>
      let some x := exactOf f a | notC "arithmetic on an infinity or NaN"
      let some y := exactOf f b | notC "arithmetic on an infinity or NaN"
      let negA := Float.isNegative f a
      let negB := Float.isNegative f b
      match op with
      | .add => return .flt f (Float.ofExact f (x.add y) (negA && negB)).bits
      | .sub => return .flt f (Float.ofExact f (x.sub y) (negA && !negB)).bits
      | .mul => return .flt f (Float.ofExact f (x.mul y) (negA != negB)).bits
      | .div =>
        if y.isZero then
          if x.isZero then notC "0/0 in a constant expression"
          let inf := f.infBits
          return .flt f (if negA != negB then Float.negate f inf else inf)
        return .flt f (Float.ofExact f (x.div y) (negA != negB)).bits
      | _ => notC "an integer operator on floating values"
    | _, _ => notC "mixed integer and floating operands"
  | .cmp op _ l r =>
    let res : Bool ← match ← evalArith s l, ← evalArith s r with
      | .int a, .int b => pure (match op with
        | .lt => a < b | .gt => a > b | .le => a ≤ b | .ge => a ≥ b
        | .eq => a == b | .ne => a != b)
      | .flt f a, .flt _ b =>
        let some x := exactOf f a | notC "a comparison with an infinity or NaN"
        let some y := exactOf f b | notC "a comparison with an infinity or NaN"
        pure (match op with
          | .lt => x.lt y | .gt => y.lt x | .le => !(y.lt x) | .ge => !(x.lt y)
          | .eq => !(x.lt y) && !(y.lt x) | .ne => x.lt y || y.lt x)
      | _, _ => notC "mixed integer and floating operands"
    return .int (if res then 1 else 0)
  | .logAnd l r =>
    if (← evalArith s l).isZero then return .int 0
    return .int (if (← evalArith s r).isZero then 0 else 1)
  | .logOr l r =>
    if !(← evalArith s l).isZero then return .int 1
    return .int (if (← evalArith s r).isZero then 0 else 1)
  | .cond c a b => if (← evalArith s c).isZero then evalArith s b else evalArith s a
  | _ => notC "an expression that is not an arithmetic constant"

/-! ## Address constants -/

/-- The value of a pointer constant (C11 6.6p9). -/
inductive PtrConst where
  /-- An integer value (0 for a null pointer). -/
  | int (v : Int)
  /-- The address of `symbol` plus `offset` bytes. -/
  | addr (symbol : String) (offset : Int)
  deriving Inhabited, BEq

def memberOffset (s : State) (c : Nat) (i : Nat) : Nat :=
  ((s.composites[c]?.bind (·.members[i]?)).map (·.offset)).getD 0

mutual
/-- The address designated by a static lvalue. -/
partial def lvalueAddr (s : State) (e : AExpr) : Option (String × Int) :=
  match e.node with
  | .var (.global sym) => some (sym, 0)
  | .stringLit sym => some (sym, 0)
  | .member x c i => (lvalueAddr s x).map fun (sym, o) => (sym, o + memberOffset s c i)
  | .deref p => match ptrConst s p with
    | some (.addr sym o) => some (sym, o)
    | _ => none
  | _ => none

/-- The value of an address constant or integer-valued pointer constant. -/
partial def ptrConst (s : State) (e : AExpr) : Option PtrConst :=
  match e.node with
  | .conv .arrayDecay x | .conv .functionDecay x | .addrOf x =>
    (lvalueAddr s x).map fun (sym, o) => .addr sym o
  | .conv .pointerToPointer x => ptrConst s x
  | .conv .nullToPointer _ => some (.int 0)
  | .conv .intToPointer x =>
    match (evalIntConst s x).run false with
    | .ok (v, _) => some (.int v)
    | .error _ => none
  | .ptrAdd p i sz sub =>
    match ptrConst s p, (evalIntConst s i).run false with
    | some (.addr sym o), .ok (k, _) =>
      some (.addr sym (if sub then o - k * sz else o + k * sz))
    | some (.int v), .ok (k, _) => some (.int (if sub then v - k * sz else v + k * sz))
    | _, _ => none
  | .intConst v => if e.ty.ty matches .nullptr then some (.int v) else none
  | _ => none
end

/-! ## Static initialisers -/

/-- The element and member types an `ITree` follows. -/
def arrayElem (t : QualType) : Option (QualType × Nat) :=
  match t.ty with
  | .array e (.fixed n) => some (e, n)
  | _ => none

/-- Folding static initialisers: errors, and the positions of the
constant expressions whose signed arithmetic overflowed (folded modulo
2^width, as GCC does; the caller warns). -/
abbrev StaticM := StateT (Array SrcPos) (Except (SrcPos × String))

/-- Fold the scalar initialiser `e` (already converted to `t`) of an object
with static storage. -/
def staticScalar (s : State) (t : QualType) (e : AExpr) : StaticM AExpr := do
  let ty := t.unqual
  let mk (n : ExprNode) : AExpr := .mk n ty .rvalue e.loc
  if t.ty.isArithmetic then
    match (evalArith s e).run false with
    | .ok (.int v, ovf) =>
      if ovf then modify (·.push e.loc)
      return mk (.intConst v)
    | .ok (.flt _ bits, ovf) =>
      if ovf then modify (·.push e.loc)
      return mk (.floatConst bits)
    | .error (.notConstant p why) =>
      -- `(long)&x`: an address constant converted to an integer of
      -- pointer width, as GCC accepts.
      if let .conv .pointerToInt a := e.node then
        if (typeLayout s t.ty).map (·.size) == some s.target.pointer.size then
          if (ptrConst s a).isSome then return e
      throw (p, s!"initializer element is not constant: {why}")
    | .error (.divByZero p) => throw (p, "division by zero in a constant expression")
  else if t.ty.isPointer || t.ty matches .nullptr then
    match ptrConst s e with
    | some _ => return e
    | none => throw (e.loc, "initializer element is not constant")
  else
    throw (e.loc, "initializer element is not a constant")

/-- Convert a resolved initialiser of an object of type `t` with static
storage to the typed form, folding every scalar. -/
partial def toStatic (s : State) (t : QualType) : ITree → StaticM StaticInit
  | .none => return .zero
  | .expr e =>
    match t.ty with
    | .composite _ | .array .. => throw (e.loc, "initializer element is not constant")
    | _ => return .scalar (← staticScalar s t e)
  | .string units => return .string units
  | .arr entries =>
    match arrayElem t with
    | some (et, n) => do
      if entries.isEmpty then return .zero
      -- The typed form lists every element (`denseTooLarge` bounds `n`).
      let mut out := Array.replicate n StaticInit.zero
      for (lo, hi, sub) in entries do
        let si ← toStatic s et sub
        for k in [lo:hi + 1] do out := out.set! k si
      return .array out
    | none => return .zero
  | .struct members =>
    match t.ty with
    | .composite c =>
      let ms := (s.composites[c]?.map (·.members)).getD #[]
      return .struct (← (members.zip ms).mapM fun (m, mem) => toStatic s mem.type m)
    | _ => return .zero
  | .uni idx v =>
    match t.ty with
    | .composite c =>
      match s.composites[c]?.bind (·.members[idx]?) with
      | some mem => return .union idx (← toStatic s mem.type v)
      | none => return .zero
    | _ => return .zero

/-! ## Flattening -/

/-- A piece of static data at a byte offset. -/
inductive Piece where
  | int (width : Nat) (value : Nat)
  | f32 (bits : Nat)
  | f64 (bits : Nat)
  | addr (symbol : String) (offset : Int)
  deriving Inhabited

structure FlatState where
  pieces : Array (Nat × Piece) := #[]
  /-- Bytes of bit-field storage units, by offset. -/
  bitBytes : Std.HashMap Nat Nat := {}

/-- The unsigned representation of `v` in `w` bits. -/
def toBits (w : Nat) (v : Int) : Nat := (v % ((2 ^ w : Nat) : Int)).toNat

partial def flattenInto (s : State) (t : QualType) (off : Nat) (si : StaticInit)
    (st : FlatState) : FlatState :=
  match si with
  | .zero => st
  | .scalar e =>
    let size := ((typeLayout s t.ty).map (·.size)).getD 0
    let push (p : Piece) := { st with pieces := st.pieces.push (off, p) }
    match e.node, t.ty with
    | .intConst v, _ => push (.int size (toBits (8 * size) v))
    | .floatConst b, .float fk =>
      match floatFormatOf s.target fk with
      | some f => if f.width == 32 then push (.f32 b) else push (.f64 b)
      | none => st
    | _, _ =>
      let a := match e.node with
        | .conv .pointerToInt a => a
        | _ => e
      match ptrConst s a with
      | some (.int v) => push (.int size (toBits (8 * size) v))
      | some (.addr sym o) => push (.addr sym o)
      | none => st
  | .string units =>
    match arrayElem t with
    | some (et, n) =>
      let es := ((typeLayout s et.ty).map (·.size)).getD 1
      Id.run do
        let mut st := st
        for h : i in [0:min n units.size] do
          st := { st with pieces := st.pieces.push (off + i * es, .int es (toBits (8 * es) units[i]!)) }
        return st
    | none => st
  | .array elems =>
    match arrayElem t with
    | some (et, _) =>
      let es := ((typeLayout s et.ty).map (·.size)).getD 0
      Id.run do
        let mut st := st
        for h : i in [0:elems.size] do
          st := flattenInto s et (off + i * es) elems[i] st
        return st
    | none => st
  | .struct members =>
    match t.ty with
    | .composite c =>
      let ms := (s.composites[c]?.map (·.members)).getD #[]
      Id.run do
        let mut st := st
        for h : i in [0:min ms.size members.size] do
          let m := ms[i]!
          match m.bitField, members[i]! with
          | some bf, .scalar e =>
            if let .intConst v := e.node then
              st := writeBits st (off + bf.unitOffset) bf.bitPos bf.width (toBits bf.width v)
          | some _, _ => pure ()
          | none, mi => st := flattenInto s m.type (off + m.offset) mi st
        return st
    | _ => st
  | .union idx v =>
    match t.ty with
    | .composite c =>
      match s.composites[c]?.bind (·.members[idx]?) with
      | some m =>
        match m.bitField, v with
        | some bf, .scalar e =>
          match e.node with
          | .intConst x => writeBits st (off + bf.unitOffset) bf.bitPos bf.width (toBits bf.width x)
          | _ => st
        | _, _ => flattenInto s m.type (off + m.offset) v st
      | none => st
    | _ => st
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

/-- The flattened form of a static initialiser of an object of `size`
bytes: items in offset order covering the object exactly, padding as
zeros, adjacent zero runs merged. -/
def flatten (s : State) (t : QualType) (size : Nat) (si : StaticInit) : Array DataItem := Id.run do
  let st := flattenInto s t 0 si {}
  let mut pieces := st.pieces
  for (b, v) in st.bitBytes.toList do
    pieces := pieces.push (b, .int 1 v)
  let sorted := pieces.qsort (fun a b => a.1 < b.1)
  let mut out : Array DataItem := #[]
  let mut pos := 0
  for (o, p) in sorted do
    if o < pos then continue
    out := pushZeros out (o - pos)
    let (item, w) : DataItem × Nat := match p with
      | .int w v => (if v == 0 then .zeros w else .int w v, w)
      | .f32 b => (if b == 0 then .zeros 4 else .float32 b, 4)
      | .f64 b => (if b == 0 then .zeros 8 else .float64 b, 8)
      | .addr sym off => (.addr sym off, s.target.pointer.size)
    out := match item with
      | .zeros n => pushZeros out n
      | it => out.push it
    pos := o + w
  if pos < size then out := pushZeros out (size - pos)
  return out

/-! ## Navigating initialised objects -/

/-- The shape of an aggregate type. -/
inductive AggInfo where
  | array (elem : QualType) (n : Nat)
  | struct (c : Nat) (ms : Array Member)
  | union (c : Nat) (ms : Array Member)

/-- The shape of `t`, if it is a complete array or structure or union. -/
def aggKind (s : State) (t : QualType) : Option AggInfo :=
  match t.ty with
  | .array e (.fixed n) => some (.array e n)
  | .composite c =>
    match s.composites[c]? with
    | some comp => if comp.isUnion then some (.union c comp.members) else some (.struct c comp.members)
    | none => none
  | _ => none

/-- The type of subobject `i` of `t`. -/
def childType (s : State) (t : QualType) (i : Nat) : Option QualType :=
  match aggKind s t with
  | some (.array e n) => if i < n then some e else none
  | some (.struct _ ms) | some (.union _ ms) => ms[i]?.map (·.type)
  | none => none

/-- Whether member `m` takes part in initialisation: unnamed bit-fields do
not (C11 6.7.9p9). -/
def _root_.LeanCFrontend.Ast.Member.initialisable (m : Member) : Bool := !(m.name.isNone && m.bitField.isSome)

/-- The first subobject of `t` that an initialiser list initialises. -/
def firstChild (s : State) (t : QualType) : Option Nat :=
  match aggKind s t with
  | some (.array _ n) => if n > 0 then some 0 else none
  | some (.struct _ ms) | some (.union _ ms) => ms.findIdx? (·.initialisable)
  | none => none

/-- The subobject of `t` after subobject `i`, in initialisation order; a
union has only one. -/
def nextChild (s : State) (t : QualType) (i : Nat) : Option Nat :=
  match aggKind s t with
  | some (.array _ n) => if i + 1 < n then some (i + 1) else none
  | some (.struct _ ms) => Id.run do
    -- Scan from the next member, stopping at the first that takes part.
    for j in [i + 1:ms.size] do
      if ms[j]!.initialisable then return some j
    return none
  | _ => none

/-- The type of the subobject at `path` (a range step by its first
element). -/
def typeAt (s : State) (t : QualType) : List (Nat × Nat) → Option QualType
  | [] => some t
  | (i, _) :: rest => (childType s t i).bind fun c => typeAt s c rest

/-- An uninitialised tree of the shape of `t`. -/
def emptyTree (s : State) (t : QualType) : ITree :=
  match aggKind s t with
  | some (.array ..) => .arr #[]
  | some (.struct _ ms) => .struct (Array.replicate ms.size .none)
  | _ => .none

/-- Whether any expression in a tree may have side effects. -/
partial def ITree.anySideEffects : ITree → Bool
  | .expr e => hasSideEffects e
  | .arr es => es.any (·.2.2.anySideEffects)
  | .struct es => es.any (·.anySideEffects)
  | .uni _ t => t.anySideEffects
  | _ => false

/-- The most elements an initialised array may have: the typed form of a
static initialiser and the steps of an automatic one list every element,
so a larger array gets a resource-limit diagnostic instead. -/
def maxInitElements : Nat := 2 ^ 24

/-- Whether a tree initialises an array of more than `maxInitElements`
elements. -/
partial def denseTooLarge (s : State) (t : QualType) : ITree → Bool
  | .arr es =>
    match arrayElem t with
    | some (et, n) => (n > maxInitElements && !es.isEmpty) || es.any fun (_, _, x) => denseTooLarge s et x
    | none => false
  | .struct ms =>
    match t.ty with
    | .composite c =>
      let mems := (s.composites[c]?.map (·.members)).getD #[]
      (ms.zip mems).any fun (x, m) => denseTooLarge s m.type x
    | _ => false
  | .uni i x =>
    match t.ty with
    | .composite c =>
      match s.composites[c]?.bind (·.members[i]?) with
      | some m => denseTooLarge s m.type x
      | none => false
    | _ => false
  | _ => false

/-- The index of the first entry whose range ends at or after `lo`. -/
def firstEntryFrom (es : Array (Nat × Nat × ITree)) (lo : Nat) : Nat := Id.run do
  let mut a := 0
  let mut b := es.size
  while a < b do
    let m := (a + b) / 2
    if es[m]!.2.1 < lo then a := m + 1 else b := m
  return a

/-- Apply `f` to the elements `lo..hi` of a sparse array: to the parts of
existing ranges that overlap, split at the boundaries, and to `none` for
the gaps. Returns the new entries and whether `f` reported overriding an
initialiser with side effects. -/
def updateRange (es : Array (Nat × Nat × ITree)) (lo hi : Nat)
    (f : ITree → Except String (ITree × Bool)) : Except String (Array (Nat × Nat × ITree) × Bool) := do
  let i := firstEntryFrom es lo
  if i == es.size then
    -- Past every range: the common case of initialisers in order.
    let (x, _) ← f .none
    return (es.push (lo, hi, x), false)
  let mut out := es.extract 0 i
  let mut lost := false
  let mut cur := lo
  let mut j := i
  while j < es.size && es[j]!.1 ≤ hi do
    let (a, b, x) := es[j]!
    let a' := max a lo
    if cur < a' then
      let (y, _) ← f .none
      out := out.push (cur, a' - 1, y)
    if a < lo then out := out.push (a, lo - 1, x)
    let b' := min b hi
    let (y, l) ← f x
    lost := lost || l
    out := out.push (a', b', y)
    if b > hi then out := out.push (hi + 1, b, x)
    cur := b' + 1
    j := j + 1
  if cur ≤ hi then
    let (y, _) ← f .none
    out := out.push (cur, hi, y)
  return (out ++ es.extract j es.size, lost)

/-- Set the subobject at `path` to `v`; a step `(lo, hi)` names elements
`lo..hi` of an array (or member `lo` when `lo = hi`). Returns the new tree
and whether the initialiser it overrode had side effects. -/
partial def ITree.setAt (s : State) (t : QualType) (tree : ITree) (path : List (Nat × Nat)) (v : ITree) :
    Except String (ITree × Bool) :=
  match path with
  | [] => return (v, tree.anySideEffects)
  | (i, hi) :: rest => do
    let some ct := childType s t i | throw "designator outside the object"
    let tree := if tree.isNone then emptyTree s t else tree
    -- A later designator into an array initialised from a string literal
    -- keeps the literal's other code units (C11 6.7.9p19).
    let tree := match tree, arrayElem t with
      | .string units, some (et, n) =>
        ITree.arr ((List.range (min n units.size)).toArray.map fun k =>
          (k, k, ITree.expr (.mk (.intConst units[k]!) et.unqual .rvalue default)))
      | x, _ => x
    match tree, aggKind s t with
    | .arr es, _ =>
      let (es', lost) ← updateRange es i hi fun x => x.setAt s ct rest v
      return (.arr es', lost)
    | .struct es, _ =>
      let (c, lost) ← es[i]!.setAt s ct rest v
      return (.struct (es.set! i c), lost)
    | .uni j cur, _ =>
      if j == i then
        let (c, lost) ← cur.setAt s ct rest v
        return (.uni i c, lost)
      let (c, _) ← ITree.none.setAt s ct rest v
      return (.uni i c, cur.anySideEffects)
    | .none, some (.union ..) =>
      let (c, lost) ← ITree.none.setAt s ct rest v
      return (.uni i c, lost)
    | _, _ =>
      throw "a designator into a subobject that was initialised as a whole is not supported"

/-- The path of the subobject an initialiser list initialises after the
one at `p` (C11 6.7.9p17): the next member or element of the innermost
aggregate that has one, a union being done after one member. After a GNU
range, the list continues from its last element, as in GCC. -/
partial def advance (s : State) (t : QualType) (p : List (Nat × Nat)) : Option (List (Nat × Nat)) :=
  if p.isEmpty then none
  else
    let parent := p.dropLast.map fun (_, hi) => (hi, hi)
    let i := p.getLast!.2
    match typeAt s t parent with
    | none => none
    | some pt =>
      match aggKind s pt with
      | some (.union ..) => advance s t parent
      | _ =>
        match nextChild s pt i with
        | some j => some (parent ++ [(j, j)])
        | none => advance s t parent

/-! ## Automatic initialisers -/

/-- The initialisation steps for an automatic object of type `t` from a
resolved initialiser, in layout order. Members not explicitly initialised
are zero-initialised (C11 6.7.9p21); unnamed bit-fields are left alone
(6.7.9p9). -/
partial def toSteps (s : State) (t : QualType) (path : Array SubobjectStep) :
    ITree → Array InitStep
  | .none => #[.zero path]
  | .expr e => #[.store path e]
  | .string units =>
    let n := (arrayElem t).map (·.2) |>.getD units.size
    #[.string path units (min n units.size)]
  | .arr entries =>
    if entries.all (·.2.2.isNone) then #[.zero path]
    else match arrayElem t with
      | some (et, n) => Id.run do
        let mut out := #[]
        let mut next := 0
        for (lo, hi, x) in entries do
          for i in [next:lo] do out := out.push (.zero (path.push (.element i)))
          for i in [lo:hi + 1] do out := out ++ toSteps s et (path.push (.element i)) x
          next := hi + 1
        for i in [next:n] do out := out.push (.zero (path.push (.element i)))
        return out
      | none => #[]
  | .struct members =>
    if members.all (·.isNone) then #[.zero path]
    else match t.ty with
      | .composite c =>
        let ms := (s.composites[c]?.map (·.members)).getD #[]
        Id.run do
          let mut out := #[]
          for h : i in [0:min ms.size members.size] do
            let m := ms[i]!
            if m.name.isNone && m.bitField.isSome then continue
            out := out ++ toSteps s m.type (path.push (.member c i)) members[i]!
          return out
      | _ => #[]
  | .uni idx v =>
    match t.ty with
    | .composite c =>
      match s.composites[c]?.bind (·.members[idx]?) with
      | some m => toSteps s m.type (path.push (.member c idx)) v
      | none => #[]
    | _ => #[]

/-! ## `constexpr` objects (C23 6.7.1) -/

/-- Whether some part of an object of this type is `volatile` or `restrict`
qualified, which a `constexpr` object may not be (C23 6.7.1p5). -/
partial def hasForbiddenConstexprQual (s : State) (t : QualType) : Bool :=
  t.quals.volatile || t.quals.restrict ||
  match t.ty with
  | .array e _ => hasForbiddenConstexprQual s e
  | .composite c =>
    match s.composites[c]? with
    | some comp => comp.members.any fun m => hasForbiddenConstexprQual s m.type
    | none => false
  | _ => false

/-- The value of an arithmetic constant as an exact rational, when finite. -/
def CVal.exact? : CVal → Option Float.Exact
  | .int v => some ⟨v, 1⟩
  | .flt fmt bits => exactOf fmt bits

/-- The first part of a `constexpr` object's initialiser that breaks C23
6.7.1p4–6: each scalar must be a constant whose value the conversion to
the member's type keeps exactly, an integer member needs an integer
constant expression, and a pointer member must be null. -/
partial def constexprProblem (s : State) (t : QualType) : ITree → Option (SrcPos × String)
  | .none | .string _ => none
  | .arr entries =>
    match arrayElem t with
    | some (et, _) => entries.findSome? fun (_, _, x) => constexprProblem s et x
    | none => none
  | .struct members =>
    match t.ty with
    | .composite c =>
      let ms := (s.composites[c]?.map (·.members)).getD #[]
      (members.zip ms).findSome? fun (m, mem) => constexprProblem s mem.type m
    | _ => none
  | .uni idx v =>
    match t.ty with
    | .composite c =>
      match s.composites[c]?.bind (·.members[idx]?) with
      | some mem => constexprProblem s mem.type v
      | none => none
    | _ => none
  | .expr e =>
    if t.ty.isPointer || t.ty matches .nullptr then
      match ptrConst s e with
      | some (.int 0) => none
      | _ => some (e.loc, "'constexpr' pointer initializer is not null")
    else if !t.ty.isArithmetic then none
    else
      -- The value before the implicit conversion to the member's type.
      let src := match e.node with
        | .conv (.assign) x | .conv (.cast) x | .conv (.toBool) x => x
        | _ => e
      if t.ty.isInteger && !src.ty.ty.isInteger then
        some (e.loc, "'constexpr' integer initializer is not an integer constant expression")
      else
        match (evalArith s src).run false, (evalArith s e).run false with
        | .ok (a, _), .ok (b, _) =>
          match a.exact?, b.exact? with
          | some x, some y =>
            if x.lt y || y.lt x then
              some (e.loc, "'constexpr' initializer not representable in type of object")
            else none
          -- An infinity or NaN converts exactly only to itself.
          | _, _ => none
        | _, _ => none

end LeanCFrontend.Elab
