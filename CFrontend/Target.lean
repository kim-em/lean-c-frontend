/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/

/-!
# Targets

Every fact about the target comes from a `Target` record. The elaborator
reads it and never hard-codes a target property.
-/

namespace CFrontend

/-- The standard integer kinds of C11 6.2.5, plus `_Bool`, plus GCC's
`__int128` and `unsigned __int128` (`__int128_t` and `__uint128_t`), whose
integer conversion rank is above `long long`. Enumerated types are not
listed here: they are distinct types that refer to one of these as their
compatible type. -/
inductive IntKind where
  | bool
  | char
  | schar
  | uchar
  | short
  | ushort
  | int
  | uint
  | long
  | ulong
  | llong
  | ullong
  /-- GCC's `__int128` (also `signed __int128` and `__int128_t`). -/
  | int128
  /-- GCC's `unsigned __int128` (also `__uint128_t`). -/
  | uint128
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

namespace IntKind

/-- Every integer kind. -/
def all : List IntKind :=
  [.bool, .char, .schar, .uchar, .short, .ushort, .int, .uint, .long, .ulong, .llong, .ullong,
   .int128, .uint128]

/-- The integer conversion rank of C11 6.3.1.1p1, as a natural number.
`_Bool` has the lowest rank; the character types share one rank; `__int128`
ranks above `long long`, as in GCC. -/
def rank : IntKind → Nat
  | .bool => 0
  | .char | .schar | .uchar => 1
  | .short | .ushort => 2
  | .int | .uint => 3
  | .long | .ulong => 4
  | .llong | .ullong => 5
  | .int128 | .uint128 => 6

/-- The spelling used in the predefined type macros (GCC's order of words,
so the spelling of every macro matches the host compiler's). -/
def macroSpelling : IntKind → String
  | .bool => "_Bool"
  | .char => "char"
  | .schar => "signed char"
  | .uchar => "unsigned char"
  | .short => "short int"
  | .ushort => "short unsigned int"
  | .int => "int"
  | .uint => "unsigned int"
  | .long => "long int"
  | .ulong => "long unsigned int"
  | .llong => "long long int"
  | .ullong => "long long unsigned int"
  | .int128 => "__int128"
  | .uint128 => "__int128 unsigned"

/-- The integer-constant suffix that gives a constant of this type, for the
types that have one (C11 6.4.4.1). Types of lower rank than `int` have no
suffix; their constants are written as `int`. `__int128` has none either
(GCC has no 128-bit integer constants). -/
def constSuffix : IntKind → String
  | .uint => "U"
  | .long => "L"
  | .ulong => "UL"
  | .llong => "LL"
  | .ullong => "ULL"
  | _ => ""

end IntKind

/-- The real floating types. -/
inductive FloatKind where
  | float
  | double
  | longDouble
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- Every real floating type. -/
def FloatKind.all : List FloatKind := [.float, .double, .longDouble]

/-- Binary floating-point formats. -/
inductive FloatFormat where
  /-- IEEE 754 binary32. -/
  | binary32
  /-- IEEE 754 binary64. -/
  | binary64
  /-- The x87 80-bit extended format (64-bit significand, explicit integer bit). -/
  | x87Extended
  /-- IEEE 754 binary128. -/
  | binary128
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- Size and alignment of a scalar type, in bytes. -/
structure ScalarLayout where
  size : Nat
  align : Nat
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- The representation of `__builtin_va_list`. -/
inductive VaListRepr where
  /-- System V AMD64 ABI §3.5.7: a one-element array of a 24-byte structure
  `{ unsigned gp_offset; unsigned fp_offset; void *overflow_arg_area;
  void *reg_save_area; }`. -/
  | sysvX86_64
  /-- AArch64 procedure call standard: a 32-byte structure
  `{ void *__stack; void *__gr_top; void *__vr_top; int __gr_offs;
  int __vr_offs; }`. -/
  | aapcs64
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

inductive ByteOrder where
  | little
  | big
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- The rules by which structures, unions and bit-fields are laid out. -/
inductive CompositeLayoutRule where
  /-- System V AMD64 ABI §3.1.2, as GCC implements it, including `packed`,
  `aligned` and `_Alignas` (`CFrontend.Layout.layout`). -/
  | sysv
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- The rule for the compatible integer type of an enum without a fixed
underlying type, and for the types of its constants. -/
inductive EnumRule where
  /-- GCC's rule, documented in `docs/AST.md` (*The enum table*): with no
  negative value, the first of `unsigned int`, `unsigned long` and
  `unsigned long long` that holds every value; otherwise the first of
  `int`, `long` and `long long`. -/
  | gcc
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- The target description. -/
structure Target where
  /-- The name used with `--target`. -/
  name : String
  /-- The architecture component that a host compiler's `-dumpmachine`
  output must start with for it to preprocess for this target. -/
  arch : String
  /-- Size and alignment of each integer kind. -/
  intLayout : IntKind → ScalarLayout
  /-- Size and alignment of object and function pointers. -/
  pointer : ScalarLayout
  /-- Size and alignment of each floating type. -/
  floatLayout : FloatKind → ScalarLayout
  /-- The format of each floating type. -/
  floatFormat : FloatKind → FloatFormat
  /-- Whether plain `char` is signed. -/
  charSigned : Bool
  sizeT : IntKind
  ptrdiffT : IntKind
  intptrT : IntKind
  uintptrT : IntKind
  intmaxT : IntKind
  uintmaxT : IntKind
  wcharT : IntKind
  wintT : IntKind
  char16T : IntKind
  char32T : IntKind
  sigAtomicT : IntKind
  /-- The type of `intN_t` for N = 8, 16, 32, 64, and of `uintN_t`. -/
  intN : Nat → IntKind
  uintN : Nat → IntKind
  /-- The type of `int_fastN_t` and `uint_fastN_t`. -/
  intFastN : Nat → IntKind
  uintFastN : Nat → IntKind
  vaList : VaListRepr
  /-- The struct, union and bit-field layout rules. -/
  compositeLayout : CompositeLayoutRule
  /-- The rule for an enum's compatible type. -/
  enumRule : EnumRule
  /-- The sizes, in bytes, for which atomic operations are lock-free (on an
  object aligned to its size). -/
  lockFreeSizes : List Nat
  /-- The sizes, in bytes, for which the atomic version of a type is aligned
  to its size (`atomicAlign`); for other sizes it keeps the type's
  alignment. -/
  atomicAlignSizes : List Nat
  /-- The largest alignment of any type (`__BIGGEST_ALIGNMENT__`). -/
  biggestAlignment : Nat
  /-- The ABI's minimum alignment for an object of array type, as
  `(size, align)`: an array object of at least `size` bytes with static
  storage is aligned to at least `align` (System V AMD64 ABI §3.1.2:
  16 and 16). It changes neither the array type's alignment (`_Alignof`)
  nor that of array members. -/
  arrayObjectAlign : Nat × Nat
  byteOrder : ByteOrder
  /-- Target-specific predefined macros (architecture and operating
  system), as `(name, body)` pairs, defined in every dialect. -/
  archMacros : List (String × String)
  /-- Predefined macros outside the reserved namespace (`linux`, `unix`),
  defined only in GNU dialects. -/
  gnuOnlyMacros : List (String × String)

namespace Target

/-- Width in bits (C11 6.2.6.2p6: the value bits and the sign bit) of an
integer kind. `_Bool` has width 1 (C23 5.2.5.3.2, `BOOL_WIDTH`); neither
target has padding bits in any other integer type. -/
def intWidth (t : Target) (k : IntKind) : Nat :=
  if k == .bool then 1 else 8 * (t.intLayout k).size

/-- Whether an integer kind is signed on this target. -/
def isSigned (t : Target) : IntKind → Bool
  | .bool => false
  | .char => t.charSigned
  | .schar | .short | .int | .long | .llong | .int128 => true
  | .uchar | .ushort | .uint | .ulong | .ullong | .uint128 => false

/-- The largest value of an integer kind. -/
def intMax (t : Target) (k : IntKind) : Nat :=
  if t.isSigned k then 2 ^ (t.intWidth k - 1) - 1
  else 2 ^ t.intWidth k - 1

/-- The smallest value of an integer kind. -/
def intMin (t : Target) (k : IntKind) : Int :=
  if t.isSigned k then -(2 ^ (t.intWidth k - 1) : Nat) else 0

/-- Whether two target records agree on every fact: every field, with the
function-valued fields compared on their whole meaningful domains (every
integer kind, every floating kind, and the widths 8, 16, 32 and 64 for
`intN`, `uintN`, `intFastN` and `uintFastN`). The records are taken apart
with anonymous constructors, so adding a field to `Target` breaks this
definition until the field is compared here too. -/
def sameFacts (a b : Target) : Bool :=
  match a, b with
  | ⟨name, arch, intLayout, pointer, floatLayout, floatFormat, charSigned, sizeT, ptrdiffT,
      intptrT, uintptrT, intmaxT, uintmaxT, wcharT, wintT, char16T, char32T, sigAtomicT, intN,
      uintN, intFastN, uintFastN, vaList, compositeLayout, enumRule, lockFreeSizes, atomicAlignSizes,
      biggestAlignment,
      arrayObjectAlign, byteOrder, archMacros, gnuOnlyMacros⟩,
    ⟨name', arch', intLayout', pointer', floatLayout', floatFormat', charSigned', sizeT',
      ptrdiffT', intptrT', uintptrT', intmaxT', uintmaxT', wcharT', wintT', char16T', char32T',
      sigAtomicT', intN', uintN', intFastN', uintFastN', vaList', compositeLayout', enumRule',
      lockFreeSizes', atomicAlignSizes', biggestAlignment', arrayObjectAlign', byteOrder', archMacros',
      gnuOnlyMacros'⟩ =>
    let widths := [8, 16, 32, 64]
    name == name' && arch == arch' &&
      IntKind.all.all (fun k => intLayout k == intLayout' k) && pointer == pointer' &&
      FloatKind.all.all (fun k => floatLayout k == floatLayout' k && floatFormat k == floatFormat' k) &&
      charSigned == charSigned' && sizeT == sizeT' && ptrdiffT == ptrdiffT' &&
      intptrT == intptrT' && uintptrT == uintptrT' && intmaxT == intmaxT' &&
      uintmaxT == uintmaxT' && wcharT == wcharT' && wintT == wintT' && char16T == char16T' &&
      char32T == char32T' && sigAtomicT == sigAtomicT' &&
      widths.all (fun n => intN n == intN' n && uintN n == uintN' n &&
        intFastN n == intFastN' n && uintFastN n == uintFastN' n) &&
      vaList == vaList' && compositeLayout == compositeLayout' && enumRule == enumRule' &&
      lockFreeSizes == lockFreeSizes' && atomicAlignSizes == atomicAlignSizes' &&
      biggestAlignment == biggestAlignment' && arrayObjectAlign == arrayObjectAlign' &&
      byteOrder == byteOrder' &&
      archMacros == archMacros' && gnuOnlyMacros == gnuOnlyMacros'

/-- Whether objects of `size` bytes are lock-free. -/
def isLockFree (t : Target) (size : Nat) : Bool := t.lockFreeSizes.contains size

/-- Whether an object of a type with this size and alignment is accessed
with lock-free atomic instructions: its size is lock-free and it is aligned
to its size. Other objects go through the generic `libatomic` entry points. -/
def isLockFreeObj (t : Target) (size align : Nat) : Bool := t.isLockFree size && decide (size ≤ align)

/-- The alignment of the atomic version of a type of the given size and
alignment (its size is the type's): the size, for the sizes in
`atomicAlignSizes`, otherwise the type's own alignment. -/
def atomicAlign (t : Target) (size align : Nat) : Nat :=
  if t.atomicAlignSizes.contains size then max size align else align

/-- LP64: `long` and pointers are 64 bits, `int` is 32. -/
def isLP64 (t : Target) : Bool :=
  (t.intLayout .long).size == 8 && t.pointer.size == 8 && (t.intLayout .int).size == 4

/-- x86-64 Linux (System V AMD64 ABI, LP64, glibc). -/
def x86_64_linux : Target where
  name := "x86_64-linux"
  arch := "x86_64"
  intLayout
    | .bool | .char | .schar | .uchar => ⟨1, 1⟩
    | .short | .ushort => ⟨2, 2⟩
    | .int | .uint => ⟨4, 4⟩
    | .long | .ulong | .llong | .ullong => ⟨8, 8⟩
    | .int128 | .uint128 => ⟨16, 16⟩
  pointer := ⟨8, 8⟩
  floatLayout
    | .float => ⟨4, 4⟩
    | .double => ⟨8, 8⟩
    | .longDouble => ⟨16, 16⟩
  floatFormat
    | .float => .binary32
    | .double => .binary64
    | .longDouble => .x87Extended
  charSigned := true
  sizeT := .ulong
  ptrdiffT := .long
  intptrT := .long
  uintptrT := .ulong
  intmaxT := .long
  uintmaxT := .ulong
  wcharT := .int
  wintT := .uint
  char16T := .ushort
  char32T := .uint
  sigAtomicT := .int
  intN
    | 8 => .schar
    | 16 => .short
    | 32 => .int
    | _ => .long
  uintN
    | 8 => .uchar
    | 16 => .ushort
    | 32 => .uint
    | _ => .ulong
  intFastN
    | 8 => .schar
    | _ => .long
  uintFastN
    | 8 => .uchar
    | _ => .ulong
  vaList := .sysvX86_64
  compositeLayout := .sysv
  enumRule := .gcc
  lockFreeSizes := [1, 2, 4, 8]
  atomicAlignSizes := [1, 2, 4, 8, 16]
  biggestAlignment := 16
  arrayObjectAlign := (16, 16)
  byteOrder := .little
  archMacros := [
    ("__x86_64", "1"), ("__x86_64__", "1"), ("__amd64", "1"), ("__amd64__", "1"),
    ("__MMX__", "1"), ("__SSE__", "1"), ("__SSE2__", "1"), ("__FXSR__", "1"),
    ("__SSE_MATH__", "1"), ("__SSE2_MATH__", "1"),
    ("__linux", "1"), ("__linux__", "1"), ("__gnu_linux__", "1"),
    ("__unix", "1"), ("__unix__", "1"), ("__ELF__", "1")]
  gnuOnlyMacros := [("linux", "1"), ("unix", "1")]

instance : Inhabited Target := ⟨x86_64_linux⟩

/-- The targets known to `--target`. -/
def all : List Target := [x86_64_linux]

def byName? (n : String) : Option Target := all.find? (·.name == n)

end Target

end CFrontend
