/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Target

/-!
# Types of the elaborated AST

Typedefs are fully expanded; a type remembers the typedef name it was
written with, for diagnostics only. Integer types keep their standard kind,
so `long` and `long long` stay distinct even where they have the same
representation. Struct and union types refer by identifier to the composite
table, enumerated types to the enum table.
-/

namespace LeanCFrontend.Ast

/-- Type qualifiers. `_Atomic` is not among them: an atomic type is a type
of its own (`CType.atomic`), because its size and alignment may differ from
those of the non-atomic type (C11 6.2.5p27). -/
structure Quals where
  const : Bool := false
  volatile : Bool := false
  restrict : Bool := false
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

namespace Quals
def none : Quals := {}
def union (a b : Quals) : Quals :=
  { const := a.const || b.const, volatile := a.volatile || b.volatile,
    restrict := a.restrict || b.restrict }
/-- `a` has all the qualifiers of `b` (C11 6.5.16.1p1). -/
def includes (a b : Quals) : Bool :=
  (a.const || !b.const) && (a.volatile || !b.volatile) && (a.restrict || !b.restrict)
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
end QualType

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
/-- Type identity, ignoring the typedef names types were written with. -/
partial def CType.same : CType → CType → Bool
  | .void, .void => true
  | .int a, .int b => a == b
  | .enum a, .enum b => a == b
  | .float a, .float b => a == b
  | .pointer a, .pointer b => QualType.same a b
  | .array a n, .array b m => QualType.same a b && n == m
  | .function f, .function g => FunType.same f g
  | .composite a, .composite b => a == b
  | .nullptr, .nullptr => true
  | .atomic a _ _, .atomic b _ _ => CType.same a b
  | _, _ => false

partial def QualType.same (a b : QualType) : Bool :=
  CType.same a.ty b.ty && a.quals == b.quals

partial def FunType.same (f g : FunType) : Bool :=
  QualType.same f.ret g.ret && f.params.length == g.params.length &&
    (f.params.zip g.params).all (fun (a, b) => QualType.same a b) &&
    f.variadic == g.variadic && f.prototyped == g.prototyped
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
  deriving Repr, Inhabited, BEq

end LeanCFrontend.Ast
