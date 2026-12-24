/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Target
import LeanCFrontend.Diagnostic
import Std.Data.HashMap

/-!
# Types of the elaborated AST

Typedefs are fully expanded; a type remembers the typedef name it was
written with, for diagnostics only. Integer types keep their standard kind,
so `long` and `long long` stay distinct even where they have the same
representation. Struct and union types refer by identifier to the composite
table, enumerated types to the enum table.
-/

namespace LeanCFrontend.Ast

/-- The value of a real floating constant: a bit pattern, tagged with its
format (`Target.FloatFormat`). `float` values are binary32 and `double`
values binary64 on both targets. A `long double` value is in the target's
`long double` format (`Target.floatFormat .longDouble`): binary64 on
`x86_64-linux-ldbl64`, the x87 80-bit extended format on `x86_64-linux`
(80 bits: sign, 15-bit exponent, explicit integer bit, 63 fraction bits),
and IEEE binary128 on `aarch64-linux`. -/
inductive FloatBits where
  /-- A binary32 (`float`) bit pattern. -/
  | binary32 (bits : BitVec 32)
  /-- A binary64 (`double`) bit pattern. -/
  | binary64 (bits : BitVec 64)
  /-- An x87 80-bit extended (`long double` on x86-64) bit pattern: bit 79
  is the sign, bits 78–64 the biased exponent, bit 63 the explicit integer
  bit and bits 62–0 the fraction. In memory it takes the first 10 bytes of
  the type's 16 (little-endian); the other 6 are padding. -/
  | x87Extended (bits : BitVec 80)
  /-- An IEEE 754 binary128 (`long double` on AArch64) bit pattern. -/
  | binary128 (bits : BitVec 128)
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

namespace FloatBits

/-- The real floating type whose values have this format (a binary64
pattern is a `double`'s; on `x86_64-linux-ldbl64` it is also a `long
double`'s). -/
def kind : FloatBits → FloatKind
  | binary32 _ => .float
  | binary64 _ => .double
  | x87Extended _ | binary128 _ => .longDouble

/-- The format of the pattern. -/
def format : FloatBits → FloatFormat
  | binary32 _ => .binary32
  | binary64 _ => .binary64
  | x87Extended _ => .x87Extended
  | binary128 _ => .binary128

/-- The bit pattern as a natural number. -/
def toNat : FloatBits → Nat
  | binary32 b => b.toNat
  | binary64 b => b.toNat
  | x87Extended b => b.toNat
  | binary128 b => b.toNat

/-- The size of the encoding in bytes (10 for the x87 format, whose
objects are 16 bytes, the last 6 padding). -/
def size : FloatBits → Nat
  | binary32 _ => 4
  | binary64 _ => 8
  | x87Extended _ => 10
  | binary128 _ => 16

/-- The bit pattern `n` (reduced modulo the width) in the format `fmt`. -/
def ofNat (fmt : FloatFormat) (n : Nat) : FloatBits :=
  match fmt with
  | .binary32 => binary32 (BitVec.ofNat 32 n)
  | .binary64 => binary64 (BitVec.ofNat 64 n)
  | .x87Extended => x87Extended (BitVec.ofNat 80 n)
  | .binary128 => binary128 (BitVec.ofNat 128 n)

/-- `+0` in the format `fmt`. -/
def zero (fmt : FloatFormat) : FloatBits := ofNat fmt 0

@[simp] theorem format_ofNat (fmt : FloatFormat) (n : Nat) : (ofNat fmt n).format = fmt := by
  cases fmt <;> rfl

@[simp] theorem toNat_lt (v : FloatBits) : v.toNat < 2 ^ (8 * v.size) := by
  cases v with
  | binary32 b => simpa [toNat, size] using b.isLt
  | binary64 b => simpa [toNat, size] using b.isLt
  | x87Extended b => simpa [toNat, size] using b.isLt
  | binary128 b => simpa [toNat, size] using b.isLt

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
(`docs/AST.md`, *Aligned types*).

`mayAlias` is not a C qualifier either: GNU `__attribute__((may_alias))`
on a typedef or a declaration of a scalar, pointer or `void` type (or at
a pointer declarator), which GCC exempts from the aliasing rules of C11
6.5p7: an access through an lvalue of such a type may access an object
of any type, as a character type's may (`docs/AST.md`, *May-alias
types*). Like `align`, it is kept through qualification and typedef
names, is part of `QualType.same`, and is ignored by compatibility
(`Quals.cvr` drops it): `D *` and `double *` are compatible for `typedef
double D __attribute__((may_alias))`; an rvalue has none. A structure or
union defined with the attribute records it in the composite table
(`Composite.mayAlias`) instead. -/
structure Quals where
  const : Bool := false
  volatile : Bool := false
  restrict : Bool := false
  align : Nat := 0
  mayAlias : Bool := false
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

namespace Quals
def none : Quals := {}
/-- The qualifiers of `a` and of `b`, with the alignment of `a` (the type
being qualified), and `mayAlias` when either has it (GCC keeps the
attribute of either type in a composite type). -/
def union (a b : Quals) : Quals :=
  { const := a.const || b.const, volatile := a.volatile || b.volatile,
    restrict := a.restrict || b.restrict, align := a.align, mayAlias := a.mayAlias || b.mayAlias }
/-- The C qualifiers alone, without an alignment or `mayAlias`. -/
def cvr (q : Quals) : Quals := { q with align := 0, mayAlias := false }
/-- `q`, `mayAlias` when `q` or `q'` is: the qualifiers of the composite
type of a type with `q` and one with `q'` (GCC 14 keeps `may_alias` from
either declaration: after `extern double x; extern D x;`, `x` is
`may_alias`). -/
def withMayAliasOf (q q' : Quals) : Quals := { q with mayAlias := q.mayAlias || q'.mayAlias }
@[simp] theorem withMayAliasOf_self (q : Quals) : q.withMayAliasOf q = q := by
  cases q; simp [withMayAliasOf]
/-- What `--emit=c` prints of the qualifiers: the C ones and `mayAlias`,
without an alignment (`Emit.TypeNames`). -/
def printed (q : Quals) : Quals := { q with align := 0 }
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
  deriving Repr, Inhabited, Hashable

/-- A qualified type. `written` is the typedef name the type was written
with, if any; it does not take part in type identity (`QualType.same`). -/
inductive QualType where
  | mk (ty : CType) (quals : Quals) (written : Option String)
  deriving Repr, Inhabited, Hashable

/-- A function type. Parameter types are the adjusted types (arrays and
functions become pointers, qualifiers removed, C11 6.7.6.3p7–8, 15). An
unprototyped type (`int f()`) has no parameter information. -/
inductive FunType where
  | mk (ret : QualType) (params : List QualType) (variadic : Bool) (prototyped : Bool)
  deriving Repr, Inhabited, Hashable

end

mutual
/-- Structural equality of types, the typedef names included (the `BEq`
of types, and it decides `=`: `CType.beqS_iff`). By structural recursion,
so that the kernel reduces it (issue #253: the derived `BEq` of these
types is `partial`, which the kernel cannot unfold). -/
def CType.beqS : CType → CType → Bool
  | .void, .void => true
  | .int a, .int b => decide (a = b)
  | .enum a, .enum b => decide (a = b)
  | .float a, .float b => decide (a = b)
  | .complex a, .complex b => decide (a = b)
  | .pointer a, .pointer b => QualType.beqS a b
  | .array a n, .array b m => QualType.beqS a b && decide (n = m)
  | .function f, .function g => FunType.beqS f g
  | .composite a, .composite b => decide (a = b)
  | .nullptr, .nullptr => true
  | .atomic a s x, .atomic b s' y => CType.beqS a b && decide (s = s') && decide (x = y)
  | _, _ => false
def QualType.beqS : QualType → QualType → Bool
  | .mk t q w, .mk t' q' w' => CType.beqS t t' && decide (q = q') && decide (w = w')
def FunType.beqS : FunType → FunType → Bool
  | .mk r ps v p, .mk r' ps' v' p' =>
    QualType.beqS r r' && QualType.beqListS ps ps' && decide (v = v') && decide (p = p')
def QualType.beqListS : List QualType → List QualType → Bool
  | [], [] => true
  | a :: as, b :: bs => QualType.beqS a b && QualType.beqListS as bs
  | _, _ => false
end

instance : BEq CType := ⟨CType.beqS⟩
instance : BEq QualType := ⟨QualType.beqS⟩
instance : BEq FunType := ⟨FunType.beqS⟩

mutual
theorem CType.beqS_iff : (a b : CType) → (CType.beqS a b = true ↔ a = b)
  | .void, b => by cases b <;> simp [CType.beqS]
  | .int x, b => by cases b <;> simp [CType.beqS]
  | .enum x, b => by cases b <;> simp [CType.beqS]
  | .float x, b => by cases b <;> simp [CType.beqS]
  | .complex x, b => by cases b <;> simp [CType.beqS]
  | .pointer x, b => by cases b <;> simp [CType.beqS, QualType.beqS_iff x]
  | .array x n, b => by cases b <;> simp [CType.beqS, QualType.beqS_iff x]
  | .function f, b => by cases b <;> simp [CType.beqS, FunType.beqS_iff f]
  | .composite x, b => by cases b <;> simp [CType.beqS]
  | .nullptr, b => by cases b <;> simp [CType.beqS]
  | .atomic x s a, b => by cases b <;> simp [CType.beqS, CType.beqS_iff x, and_assoc]
theorem QualType.beqS_iff : (a b : QualType) → (QualType.beqS a b = true ↔ a = b)
  | .mk t q w, .mk t' q' w' => by simp [QualType.beqS, CType.beqS_iff t t', and_assoc]
theorem FunType.beqS_iff : (a b : FunType) → (FunType.beqS a b = true ↔ a = b)
  | .mk r ps v p, .mk r' ps' v' p' => by
    simp [FunType.beqS, QualType.beqS_iff r r', QualType.beqListS_iff ps ps', and_assoc]
theorem QualType.beqListS_iff : (a b : List QualType) → (QualType.beqListS a b = true ↔ a = b)
  | [], b => by cases b <;> simp [QualType.beqListS]
  | x :: xs, b => by
    cases b <;> simp [QualType.beqListS, QualType.beqS_iff x, QualType.beqListS_iff xs]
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

/-- `unqual`, which compiles to `q` itself when `q` is unqualified and names
no typedef (`unqual_eq_unqualC`): no new value is made (ledger 72). -/
def unqualC (q : QualType) : QualType :=
  match q with
  | .mk _ { const := false, volatile := false, restrict := false, align := 0, mayAlias := false } none => q
  | .mk t _ _ => .mk t {} none

@[csimp] theorem unqual_eq_unqualC : @unqual = @unqualC := by
  funext q
  rcases q with ⟨t, ⟨c, v, r, a, m⟩, w⟩
  cases c <;> cases v <;> cases r <;> cases m <;> cases w <;> cases a <;> rfl

/-- `withWritten`, which compiles to `q` itself when neither `q` nor `n`
names a typedef (`withWritten_eq_withWrittenC`; `q.unqual.withWritten
q.written` of an unqualified type then makes no value, ledger 72). -/
def withWrittenC (q : QualType) (n : Option String) : QualType :=
  match q, n with
  | .mk _ _ none, none => q
  | .mk t qs _, n => .mk t qs n

@[csimp] theorem withWritten_eq_withWrittenC : @withWritten = @withWrittenC := by
  funext q n
  rcases q with ⟨t, qs, w⟩
  cases w <;> cases n <;> rfl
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

mutual
/-- A type without `may_alias` (`Quals.mayAlias`) in it, at any depth. -/
partial def CType.dropMayAlias : CType → CType
  | .pointer q => .pointer q.dropMayAlias
  | .array q n => .array q.dropMayAlias n
  | .function (.mk r ps v p) => .function (.mk r.dropMayAlias (ps.map (·.dropMayAlias)) v p)
  | .atomic b sz al => .atomic b.dropMayAlias sz al
  | t => t
/-- `CType.dropMayAlias`, and the type's own `may_alias`. -/
partial def QualType.dropMayAlias (q : QualType) : QualType :=
  .mk q.ty.dropMayAlias { q.quals with mayAlias := false } q.written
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
/-- Type identity, ignoring the typedef names types were written with (the
size and alignment of an atomic type included: those of two atomic
versions of a structure or union may differ, docs/AST.md, *Atomic
types*). Total, by structural recursion on the first type (#9). -/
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
  | .atomic a s x, .atomic b s' y => CType.same a b && s == s' && x == y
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

/-! ### Type identity on shared types

The elaborator shares the components of types: a typedef used twice in the
type it names is the same value twice, so a type can be exponentially
larger as a tree than in memory (`typedef T0 (*T1)(T0); typedef T1
(*T2)(T1); ...`, issue #19), and so can a structural comparison of two
types. The compiled code compares types with a shortcut where the two are
the same value in memory (`withPtrEq`), at every level: `ptrEqOr` takes the
shortcut for any reflexive comparison `f`, and returns `f a b` together
with the proof that it is `f a b`, so that the shortcut's own correctness
needs only `f`'s reflexivity, not its own.

Two types built separately share no component, though (two chains of
typedefs, `T{k}` and `U{k}`, of the same types, issue #329), and neither do
the composite and the components of a type of the program and of a type
built from it. Where the shortcut fails, the comparisons of such types
(`CType.same`, compiled as `CType.sameP` below; in the elaborator
compatibility and the composite type, `Elab.compatCP` and `Elab.compCM`;
in the checker compatibility, `Check.compatBP`, and `eqEraseC`, compiled as
`CType.same`; in the printer `Emit.TypeNames.sameNoAlign`) compare the
components of function types through a memo of the pairs of nodes compared
so far (`PairMemo`), by their addresses, so each pair is compared once. -/

/-- `k ()`, or `true` without evaluating it where `a` and `b` are the same
value in memory. `w` is `withPtrEq` (at a type without erased components,
which the compiler checks where `w` is given, so `ptrEqOr` itself can be
polymorphic); `f` is reflexive, so the result is `f a b` either way. -/
@[inline] def ptrEqOr {α : Type} {f : α → α → Bool}
    (w : (a b : α) → (k : Unit → Bool) → (a = b → k () = true) → Bool)
    (hw : ∀ a b k h, w a b k h = k ()) (hf : ∀ a, f a a = true) (a b : α)
    (k : Unit → { r : Bool // r = f a b }) : { r : Bool // r = f a b } :=
  ⟨w a b (fun _ => (k ()).1) (fun h => by rw [(k ()).2, h]; exact hf b), by rw [hw]; exact (k ()).2⟩

deriving instance ReflBEq for Quals, ArrayLen, IntKind, FloatKind

mutual
theorem CType.same_refl : ∀ t : CType, CType.same t t = true
  | .void | .int _ | .enum _ | .float _ | .complex _ | .composite _ | .nullptr => by
    simp [CType.same]
  | .pointer a => by simp [CType.same, QualType.same_refl a]
  | .array a _ => by simp [CType.same, QualType.same_refl a]
  | .function f => by simp [CType.same, FunType.same_refl f]
  | .atomic a _ _ => by simp [CType.same, CType.same_refl a]
theorem QualType.same_refl : ∀ a : QualType, QualType.same a a = true
  | .mk t _ _ => by simp [QualType.same, CType.same_refl t]
theorem FunType.same_refl : ∀ f : FunType, FunType.same f f = true
  | .mk r ps _ _ => by simp [FunType.same, QualType.same_refl r, QualType.sameList_refl ps]
theorem QualType.sameList_refl : ∀ l : List QualType, QualType.sameList l l = true
  | [] => by simp [QualType.sameList]
  | a :: as => by simp [QualType.sameList, QualType.same_refl a, QualType.sameList_refl as]
end

/-! ### Functions of pairs of shared types

A function of two types defined by structural recursion (`CType.same`,
type compatibility, the composite type) takes time proportional to their
trees, and on two types built separately, which share nothing, the
pointer-equality shortcut does not help: on two chains of typedefs of
function types, each taking and returning the one before, the same two
nodes are met once per path to them, exponentially many times (issue
#329). `PairMemo` records its results by the pair of the nodes' addresses,
with the two nodes, which keep the addresses from being reused;
`PairMemo.through` looks a pair up there, and otherwise computes and
records it. The walks record the pairs of the components of function types
(those with components of their own): those are the nodes reached along
several paths. The memo is a `Squash`, passed on linearly, so that what
the walks return does not depend on the addresses: their results carry
their specification (`PairRes`), and any two are equal. -/

/-- Equality of types by their address in memory, with structural equality
as the fallback the proofs need (never taken by `PairMemo.get`). -/
@[inline] def CType.ptrSame (e c : CType) : Bool :=
  withPtrEq e c (fun _ => CType.beqS e c) (fun h => h ▸ (CType.beqS_iff e e).2 rfl)

theorem CType.ptrSame_eq {e c : CType} (h : CType.ptrSame e c = true) : e = c := by
  simp only [CType.ptrSame, withPtrEq] at h
  exact (CType.beqS_iff e c).1 h

/-- Whether an unqualified type has no component type. -/
@[inline] def CType.isLeaf : CType → Bool
  | .pointer _ | .array .. | .function _ | .atomic .. => false
  | _ => true

/-- Results of `f` on pairs of types, by the pair of their addresses. -/
structure PairMemo {β : Type} (f : CType → CType → β) where
  m : Std.HashMap (UInt64 × UInt64) (CType × CType × β)
  ok : ∀ (k : UInt64 × UInt64) (e : CType × CType × β), m[k]? = some e → e.2.2 = f e.1 e.2.1

section PairMemo
variable {β : Type} {f : CType → CType → β}

def PairMemo.empty : PairMemo f := ⟨{}, fun k e he => by simp at he⟩

instance : Inhabited (Squash (PairMemo f)) := ⟨Squash.mk .empty⟩

/-- The key of a node: its address. -/
@[inline] def PairMemo.key (u : USize) : UInt64 := u.toUInt64 >>> 3

/-- The result recorded for `a` and `b` under key `k`, with its proof. The
entry there is checked to be `a` and `b` by the pointer-equality shortcut
of `ptrSame`, which holds at once: an entry is recorded under the key of
its own addresses, and the memo keeps its nodes alive. -/
def PairMemo.get (M : PairMemo f) (k : UInt64 × UInt64) (a b : CType) :
    Option { r : β // r = f a b } :=
  match h : M.m[k]? with
  | some e =>
    if hs : CType.ptrSame e.1 a && CType.ptrSame e.2.1 b then
      some ⟨e.2.2, by
        simp only [Bool.and_eq_true] at hs
        rw [M.ok k e h, CType.ptrSame_eq hs.1, CType.ptrSame_eq hs.2]⟩
    else none
  | none => none

/-- Record `r`, which is `f a b`, under key `k`. -/
def PairMemo.set (M : PairMemo f) (k : UInt64 × UInt64) (a b : CType) (r : β)
    (h : r = f a b) : PairMemo f :=
  ⟨M.m.insert k (a, b, r), fun k' e he => by
    simp only [Std.HashMap.getElem?_insert] at he
    split at he
    next => simp only [Option.some.injEq] at he; rw [← he]; exact h
    next => exact M.ok k' e he⟩

end PairMemo

/-- What a walk through a `PairMemo f` returns: the memo, and a result
that is `x`. -/
abbrev PairRes {β γ : Type} (f : CType → CType → β) (x : γ) :=
  { r : Squash (PairMemo f) × γ // r.2 = x }

instance {β γ : Type} (f : CType → CType → β) (x : γ) : Subsingleton (PairRes f x) :=
  ⟨fun ⟨⟨a, b⟩, ha⟩ ⟨⟨c, d⟩, hc⟩ => by
    simp only at ha hc; subst ha; subst hc; rw [Subsingleton.elim a c]⟩

instance {β γ : Type} (f : CType → CType → β) (x : γ) : Inhabited (PairRes f x) :=
  ⟨⟨(default, x), rfl⟩⟩

/-- `f a b`: as recorded in the memo `S` for the nodes `a` and `b`, and
otherwise by `k`, recorded. -/
@[inline] def PairMemo.through {β : Type} {f : CType → CType → β} (S : Squash (PairMemo f))
    (a b : CType) (k : Squash (PairMemo f) → PairRes f (f a b)) : PairRes f (f a b) :=
  withPtrAddr a (fun ua => withPtrAddr b (fun ub =>
    let kk := (PairMemo.key ua, PairMemo.key ub)
    Squash.lift S fun M =>
      match M.get kk a b with
      | some r => ⟨(S, r.1), r.2⟩
      | none =>
        let r := k S
        ⟨(Squash.lift r.1.1 fun M' => Squash.mk (M'.set kk a b r.1.2 r.2), r.1.2), r.2⟩)
    (fun _ _ => Subsingleton.elim _ _)) (fun _ _ => Subsingleton.elim _ _)

/-- `v a` at once where `a` and `b` are the same value in memory, `g`
being `v` on equal types; otherwise `k`. -/
@[inline] def PairMemo.sameOr {β γ : Type} {f : CType → CType → β} {g : CType → CType → γ}
    (v : CType → γ) (hv : ∀ a, g a a = v a) (S : Squash (PairMemo f)) (a b : CType)
    (k : Unit → PairRes f (g a b)) : PairRes f (g a b) :=
  withPtrAddr a (fun ua => withPtrAddr b (fun ub =>
    if ua = ub then
      if h : CType.ptrSame a b = true then
        ⟨(S, v a), by rw [← CType.ptrSame_eq h, hv]⟩
      else k ()
    else k ())
    (fun _ _ => Subsingleton.elim _ _)) (fun _ _ => Subsingleton.elim _ _)

/-- Whether a type has no components with components of their own (`int`,
`char *`): reached along several paths or not, comparing it directly
costs less than looking it up in a memo. -/
@[inline] def CType.isFlat : CType → Bool
  | .pointer q | .array q _ => q.ty.isLeaf
  | .atomic b _ _ => b.isLeaf
  | .function _ => false
  | _ => true

/-- Whether every component of a function type, its return type and its
parameters, is flat (`CType.isFlat`): then comparing it directly costs
less than a memo, which a function type with other components needs, one
for the whole type (its parameters can repeat the same pair of nodes). -/
@[inline] def FunType.isFlatParts : FunType → Bool
  | .mk r ps _ _ => r.ty.isFlat && ps.all (·.ty.isFlat)

/-- `f a b` for a component of a function type: at once where `a` and `b`
are the same value in memory, directly (`d`) where `a` has no components
with components of their own (`CType.isFlat`), and otherwise through the
memo, by `k`. -/
@[inline] def PairMemo.part {β : Type} {f : CType → CType → β}
    (v : CType → β) (hv : ∀ a, f a a = v a) (S : Squash (PairMemo f)) (a b : CType)
    (d : Unit → { r : β // r = f a b })
    (k : Squash (PairMemo f) → PairRes f (f a b)) : PairRes f (f a b) :=
  PairMemo.sameOr v hv S a b fun _ =>
    if a.isFlat then ⟨(S, (d ()).1), (d ()).2⟩ else PairMemo.through S a b k

/-- `new`, or `old` where `x` and `p` are the same value in memory (and
then `old` is `new`): so that a type built from components of another,
which turn out to be that one's own, is that one, with its nodes, rather
than a copy (the composite type of two equal types built separately).
`w` is `withPtrEq` (at a type the compiler checks where `w` is given, as
for `ptrEqOr`), with `beq` deciding equality as its fallback, which is
never taken: it is only asked of two values at the same address. -/
@[inline] def preferOld {α β : Type}
    (w : (a b : β) → (k : Unit → Bool) → (a = b → k () = true) → Bool)
    (hw : ∀ a b k h, w a b k h = k ()) (beq : β → β → Bool) (hb : ∀ a b, beq a b = true ↔ a = b)
    (x p : β) (old new : α) (h : x = p → old = new) : α :=
  have hs : (if w x p (fun _ => beq x p) (fun e => e ▸ (hb x x).2 rfl) then old else new) = new := by
    rw [hw]; by_cases hx : beq x p = true
    · simp [hx, h ((hb x p).1 hx)]
    · simp [hx]
  withPtrAddr x (fun u => withPtrAddr p (fun v =>
    if u = v then
      if w x p (fun _ => beq x p) (fun e => e ▸ (hb x x).2 rfl) then old else new
    else new)
    (fun _ _ => by simp only [hs, ite_self]))
    (fun _ _ => by simp only [withPtrAddr, hs, ite_self])

theorem preferOld_eq {α β : Type}
    (w : (a b : β) → (k : Unit → Bool) → (a = b → k () = true) → Bool)
    (hw : ∀ a b k h, w a b k h = k ()) (beq : β → β → Bool) (hb : ∀ a b, beq a b = true ↔ a = b)
    (x p : β) (old new : α) (h : x = p → old = new) : preferOld w hw beq hb x p old new h = new := by
  simp only [preferOld, withPtrAddr]
  split
  · rw [hw]; by_cases hx : beq x p = true
    · simp [hx, h ((hb x p).1 hx)]
    · simp [hx]
  · rfl

/-! ### Type identity, through the memo -/

/-- What the walks of `CType.sameM` return. -/
abbrev SameRes (x : Bool) := PairRes CType.same x

mutual
/-- `CType.same`, with the pointer-equality shortcut at every type, and
each pair of the components of function types through the memo
(`PairMemo.part`). (Each a `partial def` whose result carries its proof.) -/
partial def CType.sameM (S : Squash (PairMemo CType.same)) (a b : CType) :
    SameRes (CType.same a b) :=
  PairMemo.sameOr (fun _ => true) CType.same_refl S a b fun _ =>
    match a, b with
    | .pointer x, .pointer y =>
      let r := QualType.sameM S x y
      ⟨r.1, by simp [CType.same, r.2]⟩
    | .array x n, .array y m =>
      if h : (n == m) = true then
        let r := QualType.sameM S x y
        ⟨r.1, by simp [CType.same, r.2, h]⟩
      else ⟨(S, false), by simp [CType.same, h]⟩
    | .function f, .function g =>
      let r := FunType.sameM S f g
      ⟨r.1, by simp [CType.same, r.2]⟩
    | .atomic x s a, .atomic y s' a' =>
      if h : (s == s' && a == a') = true then
        let r := CType.sameM S x y
        ⟨r.1, by simp only [Bool.and_eq_true] at h; simp [CType.same, r.2, h]⟩
      else ⟨(S, false), by
        simp only [Bool.and_eq_true, not_and] at h
        simp only [CType.same]
        by_cases hs : (s == s') = true <;> simp_all⟩
    | a, b => ⟨(S, CType.same a b), rfl⟩

partial def QualType.sameM (S : Squash (PairMemo CType.same)) (a b : QualType) :
    SameRes (QualType.same a b) :=
  match a, b with
  | .mk t q _, .mk t' q' _ =>
    if h : (q == q') = true then
      let r := CType.sameM S t t'
      ⟨r.1, by simp [QualType.same, r.2, h]⟩
    else ⟨(S, false), by simp [QualType.same, h]⟩

/-- `QualType.sameM` of a component of a function type. -/
partial def QualType.samePartM (S : Squash (PairMemo CType.same)) (a b : QualType) :
    SameRes (QualType.same a b) :=
  match a, b with
  | .mk t q _, .mk t' q' _ =>
    if h : (q == q') = true then
      let r := PairMemo.part (fun _ => true) CType.same_refl S t t'
        (fun _ => ⟨CType.same t t', rfl⟩) fun S => CType.sameM S t t'
      ⟨r.1, by simp [QualType.same, r.2, h]⟩
    else ⟨(S, false), by simp [QualType.same, h]⟩

partial def FunType.sameM (S : Squash (PairMemo CType.same)) (f g : FunType) :
    SameRes (FunType.same f g) :=
  match f, g with
  | .mk r ps v p, .mk r' ps' v' p' =>
    if h : (v == v' && p == p') = true then
      let rr := QualType.samePartM S r r'
      if hr : rr.1.2 = true then
        let rl := QualType.sameListM rr.1.1 ps ps'
        ⟨rl.1, by simp only [Bool.and_eq_true] at h; simp [FunType.same, ← rr.2, hr, rl.2, h]⟩
      else ⟨(rr.1.1, false), by simp [FunType.same, ← rr.2, hr]⟩
    else ⟨(S, false), by
      simp only [Bool.and_eq_true, not_and] at h
      simp only [FunType.same]
      by_cases hv : (v == v') = true <;> simp_all⟩

partial def QualType.sameListM (S : Squash (PairMemo CType.same)) (l l' : List QualType) :
    SameRes (QualType.sameList l l') :=
  match l, l' with
  | [], [] => ⟨(S, true), by simp [QualType.sameList]⟩
  | a :: as, b :: bs =>
    let r := QualType.samePartM S a b
    if hr : r.1.2 = true then
      let rs := QualType.sameListM r.1.1 as bs
      ⟨rs.1, by simp [QualType.sameList, ← r.2, hr, rs.2]⟩
    else ⟨(r.1.1, false), by simp [QualType.sameList, ← r.2, hr]⟩
  | [], _ :: _ | _ :: _, [] => ⟨(S, false), by simp [QualType.sameList]⟩
end

/-- `FunType.same`, through a memo of its own (`FunType.sameM`). -/
def FunType.sameF (f g : FunType) : { r : Bool // r = FunType.same f g } :=
  ⟨(FunType.sameM default f g).1.2, (FunType.sameM default f g).2⟩

/-- `QualType.sameList`, through a memo of its own (`QualType.sameListM`). -/
def QualType.sameListF (l l' : List QualType) : { r : Bool // r = QualType.sameList l l' } :=
  ⟨(QualType.sameListM default l l').1.2, (QualType.sameListM default l l').2⟩

mutual
/-- `CType.same`, with the pointer-equality shortcut at every type, and
the function types whose components are not all flat through the memo,
one for each (`FunType.sameF`), from there on: most types are small, and
compared directly (without building the memo's results); two types built
separately from shared components are compared once per pair of their
nodes. -/
def CType.sameP (a b : CType) : { r : Bool // r = CType.same a b } :=
  ptrEqOr withPtrEq (fun _ _ _ _ => rfl) CType.same_refl a b fun _ =>
    match a, b with
    | .pointer x, .pointer y => ⟨(QualType.sameP x y).1, by simp [CType.same, (QualType.sameP x y).2]⟩
    | .array x n, .array y m =>
      ⟨(QualType.sameP x y).1 && n == m, by simp [CType.same, (QualType.sameP x y).2]⟩
    | .function f, .function g => ⟨(FunType.sameP f g).1, by simp [CType.same, (FunType.sameP f g).2]⟩
    | .atomic x s a, .atomic y s' a' =>
      ⟨(CType.sameP x y).1 && s == s' && a == a', by simp [CType.same, (CType.sameP x y).2]⟩
    | a, b => ⟨CType.same a b, rfl⟩
termination_by structural a
def QualType.sameP (a b : QualType) : { r : Bool // r = QualType.same a b } :=
  ptrEqOr withPtrEq (fun _ _ _ _ => rfl) QualType.same_refl a b fun _ =>
    match a, b with
    | .mk t q _, .mk t' q' _ =>
      ⟨(CType.sameP t t').1 && q == q', by simp [QualType.same, (CType.sameP t t').2]⟩
termination_by structural a
def FunType.sameP (f g : FunType) : { r : Bool // r = FunType.same f g } :=
  if f.isFlatParts then
    match f, g with
    | .mk r ps v p, .mk r' ps' v' p' =>
      ⟨(QualType.sameP r r').1 && (QualType.sameListD ps ps').1 && v == v' && p == p', by
        simp [FunType.same, (QualType.sameP r r').2, (QualType.sameListD ps ps').2]⟩
  else FunType.sameF f g
termination_by structural f
/-- `QualType.sameList`, directly. -/
def QualType.sameListD : (l l' : List QualType) → { r : Bool // r = QualType.sameList l l' }
  | [], [] => ⟨true, by simp [QualType.sameList]⟩
  | a :: as, b :: bs =>
    ⟨(QualType.sameP a b).1 && (QualType.sameListD as bs).1, by
      simp [QualType.sameList, (QualType.sameP a b).2, (QualType.sameListD as bs).2]⟩
  | [], _ :: _ | _ :: _, [] => ⟨false, by simp [QualType.sameList]⟩
termination_by structural l => l
end

/-- `QualType.sameList`: directly where every type is flat, and otherwise
through one memo (`QualType.sameListF`). -/
def QualType.sameListP (l l' : List QualType) : { r : Bool // r = QualType.sameList l l' } :=
  if l.all (·.ty.isFlat) then QualType.sameListD l l' else QualType.sameListF l l'

/-! The compiled code computes `CType.same` and the others by
`CType.sameP` (`@[csimp]`), and so through the memo where types have
components shared along several paths. (`FunType.same` and
`QualType.sameList` too: compiled before the theorems below, they call the
structural `QualType.same`.) -/

def CType.sameFast (a b : CType) : Bool := (CType.sameP a b).1
def QualType.sameFast (a b : QualType) : Bool := (QualType.sameP a b).1
def FunType.sameFast (f g : FunType) : Bool := (FunType.sameP f g).1
def QualType.sameListFast (l l' : List QualType) : Bool := (QualType.sameListP l l').1

@[csimp] theorem CType.same_eq_sameFast : @CType.same = @CType.sameFast := by
  funext a b; exact (CType.sameP a b).2.symm
@[csimp] theorem QualType.same_eq_sameFast : @QualType.same = @QualType.sameFast := by
  funext a b; exact (QualType.sameP a b).2.symm
@[csimp] theorem FunType.same_eq_sameFast : @FunType.same = @FunType.sameFast := by
  funext f g; exact (FunType.sameP f g).2.symm
@[csimp] theorem QualType.sameList_eq_sameListFast : @QualType.sameList = @QualType.sameListFast := by
  funext l l'; exact (QualType.sameListP l l').2.symm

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
  /-- The alignment the member's declaration specifies with `_Alignas`
  (C11 6.7.5, C23's `alignas` too), the largest of its alignment
  specifiers, with `_Alignas(type)` giving the type's alignment; none
  without one, and for `_Alignas(0)` alone, which has no effect. Always
  none for a bit-field (6.7.5p2). The analogue for members of
  `DeclLoc.alignas` (#117), kept apart from `align`, the resulting
  alignment. -/
  alignas : Option Nat := none
  /-- The alignment the member's declaration specifies with GCC's `aligned`
  attribute (`__attribute__((aligned(N)))`, `[[gnu::aligned(N)]]`), the
  largest of those it has (`aligned` without an argument is the target's
  largest alignment); none without one. An aligned typedef in the type is
  not one (`Quals.align`). The analogue for members of `DeclLoc.gnuAligned`
  (#117). -/
  gnuAligned : Option Nat := none
  /-- The member declaration (struct-declaration, C11 6.7.2.1p1) it comes
  from, from its first specifier to its `;`, whose position
  (`declRange.stop`) is the `;`'s. The members that the declarators of one
  declaration declare (`int a, b;`) share it; an anonymous structure or
  union member has its own. None when typing had no tokens to place the
  `;` (`Elab.DeclSource`), as `DeclLoc.scopeStart`. A structure or union
  defined inside the declaration (`struct inner { int a; } in;`) has its
  `Composite.defRange` inside this range. -/
  declRange : Option SrcRange := none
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
  /-- GCC's `transparent_union` (docs/AST.md, *Transparent unions*): a
  union whose first member is of integer or pointer type and of the
  union's size. An argument for a parameter of this type may have a
  member's type (`ConvKind.toTransparentUnion`), and is passed as the
  first member. -/
  transparentUnion : Bool := false
  /-- GCC's `may_alias` on the definition (docs/AST.md, *May-alias
  types*): an access through an lvalue of this type, or of a member of
  one, may access an object of any type (C11 6.5p7 does not apply). -/
  mayAlias : Bool := false
  /-- Set by linking only (`Link.link`; docs/AST.md, *The composite
  table*): for an incomplete tagged entry that stands for the forward
  declarations of units linked with several different completions of the
  tag in other units, those completions (their entries in the linked
  table). It is compatible with each of them (C11 6.2.7p1: compatibility
  across translation units is not transitive; `Program.linkedTagCompat`),
  and with no completion of its own units. Empty in the table of one
  translation unit. -/
  linkedForward : Array CompositeId := #[]
  /-- Set by linking only (`Link.link`; docs/AST.md, *The composite
  table*): for a complete entry, the other complete entries, of the same
  kind and tag (or both untagged), of definitions in other units that are
  compatible with its own though not the same type (C11 6.2.7p1: an
  array of unknown length and one of a constant length, a function type
  with and one without a prototype, an enumerated type and its compatible
  integer type, a union's members in another order, or a composite reached
  through them, or one incomplete in one unit only, or such an entry
  above; `Program.linkedTagCompat`). Compatibility across translation
  units is not transitive: two entries that both list a third need not be
  compatible. Empty in the table of one translation unit. -/
  linkedCompatible : Array CompositeId := #[]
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

end LeanCFrontend.Ast
