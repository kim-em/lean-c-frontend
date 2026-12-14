/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import CFrontend.Target
import CFrontend.Diagnostic

/-!
# Types of the elaborated AST

Typedefs are fully expanded; a type remembers the typedef name it was
written with, for diagnostics only. Integer types keep their standard kind,
so `long` and `long long` stay distinct even where they have the same
representation. Struct and union types refer by identifier to the composite
table, enumerated types to the enum table.
-/

namespace CFrontend.Ast

/-- The value of a real floating constant: an IEEE 754 bit pattern, tagged
with its format. `float` values are binary32 and `double` values binary64
on both targets. `long double` values are not supported (they are rejected
with `unsupported.long-double`), so there is no constructor for them; when
they are, the x87 80-bit extended format (x86-64) will be a `BitVec 80` and
binary128 (AArch64) a `BitVec 128`. -/
inductive FloatBits where
  /-- A binary32 (`float`) bit pattern. -/
  | binary32 (bits : BitVec 32)
  /-- A binary64 (`double`) bit pattern. -/
  | binary64 (bits : BitVec 64)
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

namespace FloatBits

/-- The real floating type whose values have this format. -/
def kind : FloatBits → FloatKind
  | binary32 _ => .float
  | binary64 _ => .double

/-- The bit pattern as a natural number. -/
def toNat : FloatBits → Nat
  | binary32 b => b.toNat
  | binary64 b => b.toNat

/-- The size of the encoding in bytes. -/
def size : FloatBits → Nat
  | binary32 _ => 4
  | binary64 _ => 8

/-- The bit pattern `n` (reduced modulo the width) in the format of `fk`:
binary32 for `float`, binary64 otherwise. -/
def ofNat (fk : FloatKind) (n : Nat) : FloatBits :=
  match fk with
  | .float => binary32 (BitVec.ofNat 32 n)
  | _ => binary64 (BitVec.ofNat 64 n)

/-- `+0` in the format of `fk`. -/
def zero (fk : FloatKind) : FloatBits := ofNat fk 0

@[simp] theorem toNat_lt (v : FloatBits) : v.toNat < 2 ^ (8 * v.size) := by
  cases v with
  | binary32 b => simpa [toNat, size] using b.isLt
  | binary64 b => simpa [toNat, size] using b.isLt

end FloatBits

/-- Type qualifiers. `_Atomic` is not among them: an atomic type is a type
of its own (`CType.atomic`), because its size and alignment may differ from
those of the non-atomic type (C11 6.2.5p27).

`align` is not a C qualifier but travels like one: the alignment, in bytes,
that GNU `__attribute__((aligned(N)))` on a typedef or at a pointer
declarator gives the type, as GCC gives it to the typedef's type (`typedef
int T __attribute__((aligned(16)))`: `sizeof (T)` is 4, `_Alignof (T)` is
16). 0 means the type's own alignment; otherwise it is a power of 2 larger
than that. It is kept through qualification and typedef names, dropped
with the qualifiers (lvalue conversion, casts), and ignored by
compatibility (`T *` and `int *` are compatible). The size never changes.
Every object, member and composite records the alignment it gets from it
(`docs/AST.md`, *Aligned types*). -/
structure Quals where
  const : Bool := false
  volatile : Bool := false
  restrict : Bool := false
  align : Nat := 0
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

namespace Quals
def none : Quals := {}
/-- The qualifiers of `a` and of `b`, with the alignment of `a` (the type
being qualified). -/
def union (a b : Quals) : Quals :=
  { const := a.const || b.const, volatile := a.volatile || b.volatile,
    restrict := a.restrict || b.restrict, align := a.align }
/-- The C qualifiers alone, without an alignment. -/
def cvr (q : Quals) : Quals := { q with align := 0 }
/-- `a` has all the qualifiers of `b` (C11 6.5.16.1p1). -/
def includes (a b : Quals) : Bool :=
  (a.const || !b.const) && (a.volatile || !b.volatile) && (a.restrict || !b.restrict)
/-- No C qualifier (an alignment may be present). -/
def isNone (q : Quals) : Bool := !q.const && !q.volatile && !q.restrict
end Quals

/-- The index of a struct or union in the composite table. -/
abbrev CompositeId := Nat
/-- The index of an enumerated type in the enum table. -/
abbrev EnumId := Nat

/-- The length of an array type. -/
inductive ArrayLen where
  | fixed (n : Nat)
  /-- An incomplete array type, `T[]`. -/
  | incomplete
  /-- A variable length array (C11 6.7.6.2p4): the element count is the
  value of the hidden automatic object `bound`, of type `size_t`, which a
  `Stmt.vlaBound` sets when the declarator is reached. -/
  | variable (bound : String)
  /-- A variable length array of unspecified size, `T[*]`: only in the
  parameter types of a function type (6.7.6.2p4, 6.7.6.3p12), where every
  variable bound of a parameter's type is unspecified, and in the type of a
  lifted block-scope `static` of variably modified type (`Stmt.vmStatic`)
  whose variable length arrays cannot all be made incomplete
  (`int (*)[*][*]`), where every bound is, and in a cast in a static
  initialiser. -/
  | unspecified
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

mutual

/-- An unqualified type. -/
inductive CType where
  | void
  /-- A standard integer type, including `_Bool` and the character types. -/
  | int (k : IntKind)
  /-- An enumerated type, by its entry in the enum table. -/
  | enum (id : EnumId)
  | float (k : FloatKind)
  /-- The complex type whose corresponding real type is the floating type
  `k` (C11 6.2.5p11): `float _Complex`, `double _Complex`, or `long double
  _Complex`, of which only declarations are supported. Its value is a real
  part and an imaginary part, laid out as two consecutive objects of type
  `k` (6.2.5p13). -/
  | complex (k : FloatKind)
  | pointer (pointee : QualType)
  | array (elem : QualType) (len : ArrayLen)
  | function (f : FunType)
  /-- A structure or union, by its entry in the composite table. -/
  | composite (id : CompositeId)
  /-- C23 `nullptr_t`. Its only value is `nullptr`. -/
  | nullptr
  /-- The atomic version of the unqualified type `base` (C11 6.2.5p27,
  6.7.2.4, 6.7.3), written `_Atomic(T)` or with the `_Atomic` qualifier. It
  records its own size and alignment, which the target derives from the
  base type's (`Target.atomicAlign`). The base is a complete object type that
  is neither an array, a function nor atomic. -/
  | atomic (base : CType) (size align : Nat)
  deriving Repr, Inhabited, BEq, Hashable

/-- A qualified type. `written` is the typedef name the type was written
with, if any; it does not take part in type identity (`QualType.same`). -/
inductive QualType where
  | mk (ty : CType) (quals : Quals) (written : Option String)
  deriving Repr, Inhabited, BEq, Hashable

/-- A function type. Parameter types are the adjusted types (arrays and
functions become pointers, qualifiers removed, C11 6.7.6.3p7–8, 15). An
unprototyped type (`int f()`) has no parameter information. -/
inductive FunType where
  | mk (ret : QualType) (params : List QualType) (variadic : Bool) (prototyped : Bool)
  deriving Repr, Inhabited, BEq, Hashable

end

namespace QualType
def ty : QualType → CType | .mk t _ _ => t
def quals : QualType → Quals | .mk _ q _ => q
def written : QualType → Option String | .mk _ _ w => w
def ofType (t : CType) : QualType := .mk t {} none
def withQuals (q : QualType) (qs : Quals) : QualType := .mk q.ty qs q.written
def addQuals (q : QualType) (qs : Quals) : QualType := .mk q.ty (q.quals.union qs) q.written
def unqual (q : QualType) : QualType := .mk q.ty {} none
def withWritten (q : QualType) (n : Option String) : QualType := .mk q.ty q.quals n
/-- The type with the alignment `n` of an aligned typedef (`Quals.align`). -/
def withAlign (q : QualType) (n : Nat) : QualType := q.withQuals { q.quals with align := n }
end QualType

mutual
/-- A type without the alignments of aligned typedefs (`Quals.align`) in
it, at any depth: what `--emit=c`, which spells no typedef names, prints
for it. -/
partial def CType.dropAlign : CType → CType
  | .pointer q => .pointer q.dropAlign
  | .array q n => .array q.dropAlign n
  | .function (.mk r ps v p) => .function (.mk r.dropAlign (ps.map (·.dropAlign)) v p)
  | .atomic b sz al => .atomic b.dropAlign sz al
  | t => t
/-- `CType.dropAlign`, and the type's own alignment. -/
partial def QualType.dropAlign (q : QualType) : QualType :=
  .mk q.ty.dropAlign { q.quals with align := 0 } q.written
end

namespace CType
/-- The non-atomic version of a type (C11 6.2.5p27). -/
def nonAtomic : CType → CType
  | .atomic b _ _ => b
  | t => t
def isAtomic : CType → Bool
  | .atomic .. => true
  | _ => false
end CType

namespace QualType
/-- The type of the value of an lvalue of this type (C11 6.3.2.1p2): its
unqualified, non-atomic version. -/
def valueType (q : QualType) : QualType :=
  if q.ty.isAtomic then .mk q.ty.nonAtomic {} none else q.unqual.withWritten q.written
/-- The unqualified, non-atomic version of a type, as `typeof_unqual`
gives it (C23 6.7.2.5p5). -/
def unqualNonAtomic (q : QualType) : QualType := .mk q.ty.nonAtomic {} none
end QualType

namespace FunType
def ret : FunType → QualType | .mk r _ _ _ => r
def params : FunType → List QualType | .mk _ ps _ _ => ps
def variadic : FunType → Bool | .mk _ _ v _ => v
def prototyped : FunType → Bool | .mk _ _ _ p => p
end FunType

mutual
/-- Type identity, ignoring the typedef names types were written with.
Total, by structural recursion on the first type (#9). -/
def CType.same : CType → CType → Bool
  | .void, .void => true
  | .int a, .int b => a == b
  | .enum a, .enum b => a == b
  | .float a, .float b => a == b
  | .complex a, .complex b => a == b
  | .pointer a, .pointer b => QualType.same a b
  | .array a n, .array b m => QualType.same a b && n == m
  | .function f, .function g => FunType.same f g
  | .composite a, .composite b => a == b
  | .nullptr, .nullptr => true
  | .atomic a _ _, .atomic b _ _ => CType.same a b
  | _, _ => false
termination_by structural t => t

def QualType.same : QualType → QualType → Bool
  | .mk t q _, .mk t' q' _ => CType.same t t' && q == q'
termination_by structural a => a

def FunType.same : FunType → FunType → Bool
  | .mk r ps v p, .mk r' ps' v' p' =>
    QualType.same r r' && QualType.sameList ps ps' && v == v' && p == p'
termination_by structural f => f

/-- Pointwise `QualType.same` of two lists of the same length. -/
def QualType.sameList : List QualType → List QualType → Bool
  | [], [] => true
  | a :: as, b :: bs => QualType.same a b && QualType.sameList as bs
  | _, _ => false
termination_by structural l => l
end

/-! ## The composite table -/

/-- The layout of a bit-field. Bit positions count from the least
significant bit of the storage unit, read as a little-endian integer. -/
structure BitFieldLayout where
  /-- Byte offset of the storage unit within the composite. -/
  unitOffset : Nat
  /-- Size of the storage unit in bytes. Volatile accesses read and write
  exactly this unit. -/
  unitSize : Nat
  /-- Position of the field's least significant bit within the unit. -/
  bitPos : Nat
  width : Nat
  signed : Bool
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- One member of a structure or union. -/
structure Member where
  /-- `none` for unnamed bit-fields and anonymous structures and unions. -/
  name : Option String
  type : QualType
  /-- Byte offset. For a bit-field, the offset of the byte that contains
  its first bit. -/
  offset : Nat
  bitField : Option BitFieldLayout := none
  /-- The alignment the member is placed at, in bytes: its type's
  alignment, raised by `aligned` or `_Alignas`; for a packed member (of a
  packed composite, or with its own `packed` attribute), the explicit
  alignment alone (1 when there is none). This is what GNU `__alignof__`
  gives for the member. -/
  align : Nat := 1
  deriving Repr, Inhabited, BEq

/-- An entry of the composite table. -/
structure Composite where
  tag : Option String
  isUnion : Bool
  /-- Members in declaration order; empty while incomplete. -/
  members : Array Member
  size : Nat
  align : Nat
  complete : Bool
  hasFlexibleArray : Bool
  packed : Bool
  /-- Whether the tag was declared at file scope (and so is visible there). -/
  fileScope : Bool := true
  /-- Whether it was declared inside a function body (in a block, or in a
  parameter list there), so that it is local to the function. -/
  inFunction : Bool := false
  /-- Its definition, from the `struct` or `union` keyword to the closing
  brace, where the type is completed; `none` while incomplete. -/
  defRange : Option SrcRange := none
  deriving Repr, Inhabited, BEq

/-- An entry of the enum table. -/
structure EnumInfo where
  tag : Option String
  /-- The compatible integer type (C11 6.7.2.2p4). -/
  compatible : IntKind
  /-- C23 fixed underlying type, if one was given. -/
  fixedUnderlying : Bool
  /-- The enumerators and their values. -/
  enumerators : Array (String × Int)
  /-- Whether the enumeration constants have the enumerated type (with a
  fixed underlying type, or when some value is outside `int`); otherwise
  they have type `int`. -/
  constantsHaveEnumType : Bool := false
  complete : Bool
  /-- Whether the enum was declared at file scope (and so its tag and
  constants are visible there). -/
  fileScope : Bool := true
  /-- Whether it was declared inside a function body (in a block, or in a
  parameter list there), so that it is local to the function. -/
  inFunction : Bool := false
  /-- Its definition, from the `enum` keyword to the closing brace of the
  enumerator list, where the type is completed; `none` without one (C23
  `enum E : T;` is complete but has none). -/
  defRange : Option SrcRange := none
  deriving Repr, Inhabited, BEq

end CFrontend.Ast
