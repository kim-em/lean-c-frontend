/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Asm

/-!
# Targets

Every fact about the target comes from a `Target` record. The elaborator
reads it and never hard-codes a target property.
-/

namespace LeanCFrontend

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
  /-- GCC's integer type of exactly `width` bits, signed or unsigned, which
  no standard type has (`bitsWidthOK`): the type of the value of a
  bit-field of that width, of a narrower width than its declared type
  (`unsigned long x : 40`, `int y : 5`). A value of one wider than `int`
  does not promote (C11 6.3.1.1p2, as GCC applies it), so that arithmetic
  on it is done at its width; a narrower one promotes to `int`. Objects
  may have such a type (declared with `typeof` of such a value, as in
  GCC); they are stored as the standard type of the next width
  (`carrier`), whose size and alignment they have. -/
  | bits (signed : Bool) (width : Nat)
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

namespace IntKind

/-- Every integer kind. -/
def all : List IntKind :=
  [.bool, .char, .schar, .uchar, .short, .ushort, .int, .uint, .long, .ulong, .llong, .ullong,
   .int128, .uint128]

/-- The integer conversion rank of C11 6.3.1.1p1, as a natural number.
`_Bool` has the lowest rank; the character types share one rank; `__int128`
ranks above `long long`, as in GCC. A `bits` type ranks by its width among
the standard types above `int` (GCC orders integer types by precision):
between `int` and `long` below 64 bits, between `long long` and `__int128`
above; one narrower than `int` ranks below it (and promotes to it). -/
def rank : IntKind → Nat
  | .bool => 0
  | .char | .schar | .uchar => 1000
  | .short | .ushort => 2000
  | .int | .uint => 3000
  | .long | .ulong => 4000
  | .llong | .ullong => 5000
  | .int128 | .uint128 => 6000
  | .bits _ w => if w < 32 then 2968 + w else if w < 64 then 3000 + w else 5000 + w

/-- The standard type of the next width, whose storage holds the values of
a `bits` type: a character type, `short`, `int`, `long` or `__int128` of
its signedness (both targets have 8-, 16-, 32-, 64- and 128-bit types of
these); any other kind is its own. -/
def carrier : IntKind → IntKind
  | .bits s w =>
    if w < 8 then (if s then .schar else .uchar)
    else if w < 16 then (if s then .short else .ushort)
    else if w < 32 then (if s then .int else .uint)
    else if w < 64 then (if s then .long else .ulong)
    else (if s then .int128 else .uint128)
  | k => k

/-- The widths a `bits` type has: those below 128 that no standard type
has, on both targets (8, 16, 32 and 64 bits are those of `char`, `short`,
`int` and `long`). -/
def bitsWidthOK (w : Nat) : Bool := 0 < w && w < 128 && w != 8 && w != 16 && w != 32 && w != 64

/-- Whether an integer kind is one that occurs: a `bits` type only of a
width `bitsWidthOK` allows. -/
def wf : IntKind → Bool
  | .bits _ w => bitsWidthOK w
  | _ => true

/-- Every `bits` type. -/
def allBits : List IntKind :=
  ((List.range 128).filter bitsWidthOK).flatMap fun w => [.bits true w, .bits false w]

/-- Whether this is a `bits` type. -/
def isBits : IntKind → Bool
  | .bits .. => true
  | _ => false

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
  | .bits s w => s!"{if s then "" else "unsigned "}{w}-bit integer"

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
  `aligned` and `_Alignas` (`LeanCFrontend.Layout.layout`). -/
  | sysv
  /-- The AArch64 procedure call standard (AAPCS64), as
  `aarch64-linux-gnu-gcc` implements it: members are placed as under
  `sysv`, but the declared type of an unnamed bit-field counts towards the
  composite's alignment like that of a named one, and a zero-width
  bit-field's declared type (and explicit alignment) counts even in a
  packed composite (`LeanCFrontend.Layout.LayoutAbi.aapcs64`). -/
  | aapcs64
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
  /-- Size and alignment of each complex type, by its corresponding real
  type (C11 6.2.5p13: the real part, then the imaginary part, each laid out
  as the real type; both targets give it twice the real type's size and the
  real type's alignment). -/
  complexLayout : FloatKind → ScalarLayout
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
  /-- The sizes, in bytes, for which the `__sync_*` builtins have a
  compare-and-swap (`__GCC_HAVE_SYNC_COMPARE_AND_SWAP_N`). This can include
  sizes that are not lock-free in the `__atomic_always_lock_free` sense. -/
  syncCasSizes : List Nat
  /-- The largest alignment of any type (`__BIGGEST_ALIGNMENT__`). -/
  biggestAlignment : Nat
  /-- The ABI's minimum alignment for an object of array type, as
  `(size, align)`: an array object of at least `size` bytes with static
  storage is aligned to at least `align` (System V AMD64 ABI §3.1.2:
  16 and 16; AAPCS64 has none, `(0, 1)`). It changes neither the array
  type's alignment (`_Alignof`) nor that of array members. -/
  arrayObjectAlign : Nat × Nat
  byteOrder : ByteOrder
  /-- Target-specific predefined macros (architecture and operating
  system), as `(name, body)` pairs, defined in every dialect. -/
  archMacros : List (String × String)
  /-- Predefined macros outside the reserved namespace (`linux`, `unix`),
  defined only in GNU dialects. -/
  gnuOnlyMacros : List (String × String)
  /-- The inline-assembly facts: register classes and clobber names. -/
  asm : AsmTarget
  /-- The options a host compiler for `arch` needs to compile for this
  target (`-mlong-double-64` for `x86_64_linux_ldbl64`): the external
  preprocessor's probe and command line pass them, and so must a compiler
  of the `--emit=c` output. -/
  ccFlags : List String

namespace Target

/-- Width in bits (C11 6.2.6.2p6: the value bits and the sign bit) of an
integer kind. `_Bool` has width 1 (C23 5.2.5.3.2, `BOOL_WIDTH`), a `bits`
type its own (at least 1); neither target has padding bits in any other
integer type. -/
def intWidth (t : Target) (k : IntKind) : Nat :=
  if k == .bool then 1 else
  match k with
  | .bits _ w => max w 1
  | _ => 8 * (t.intLayout k).size

/-- Whether an integer kind is signed on this target. -/
def isSigned (t : Target) : IntKind → Bool
  | .bool => false
  | .char => t.charSigned
  | .schar | .short | .int | .long | .llong | .int128 => true
  | .uchar | .ushort | .uint | .ulong | .ullong | .uint128 => false
  | .bits s _ => s

/-- The largest value of an integer kind. -/
def intMax (t : Target) (k : IntKind) : Nat :=
  if t.isSigned k then 2 ^ (t.intWidth k - 1) - 1
  else 2 ^ t.intWidth k - 1

/-- The smallest value of an integer kind. -/
def intMin (t : Target) (k : IntKind) : Int :=
  if t.isSigned k then -(2 ^ (t.intWidth k - 1) : Nat) else 0

/-- Convert `v` to integer kind `k` (C11 6.3.1.3): modulo 2^width for
unsigned kinds; for signed kinds GCC also reduces modulo 2^width. -/
def wrapInt (t : Target) (k : IntKind) (v : Int) : Int :=
  if k == .bool then (if v == 0 then 0 else 1)
  else
    let w := t.intWidth k
    let m : Int := (2 ^ w : Nat)
    let r := v % m
    let r := if r < 0 then r + m else r
    if t.isSigned k && r > (t.intMax k : Int) then r - m else r

/-- Whether two target records agree on every fact: every field, with the
function-valued fields compared on their whole meaningful domains (every
integer kind, every floating kind, and the widths 8, 16, 32 and 64 for
`intN`, `uintN`, `intFastN` and `uintFastN`). The records are taken apart
with anonymous constructors, so adding a field to `Target` breaks this
definition until the field is compared here too. -/
def sameFacts (a b : Target) : Bool :=
  match a, b with
  | ⟨name, arch, intLayout, pointer, floatLayout, floatFormat, complexLayout, charSigned, sizeT, ptrdiffT,
      intptrT, uintptrT, intmaxT, uintmaxT, wcharT, wintT, char16T, char32T, sigAtomicT, intN,
      uintN, intFastN, uintFastN, vaList, compositeLayout, enumRule, lockFreeSizes, atomicAlignSizes,
      syncCasSizes, biggestAlignment, arrayObjectAlign, byteOrder, archMacros, gnuOnlyMacros, asm,
      ccFlags⟩,
    ⟨name', arch', intLayout', pointer', floatLayout', floatFormat', complexLayout', charSigned', sizeT',
      ptrdiffT', intptrT', uintptrT', intmaxT', uintmaxT', wcharT', wintT', char16T', char32T',
      sigAtomicT', intN', uintN', intFastN', uintFastN', vaList', compositeLayout', enumRule',
      lockFreeSizes', atomicAlignSizes', syncCasSizes', biggestAlignment', arrayObjectAlign',
      byteOrder', archMacros',
      gnuOnlyMacros', asm', ccFlags'⟩ =>
    let widths := [8, 16, 32, 64]
    name == name' && arch == arch' &&
      IntKind.all.all (fun k => intLayout k == intLayout' k) &&
      IntKind.allBits.all (fun k => intLayout k == intLayout' k) && pointer == pointer' &&
      FloatKind.all.all (fun k => floatLayout k == floatLayout' k && floatFormat k == floatFormat' k &&
        complexLayout k == complexLayout' k) &&
      charSigned == charSigned' && sizeT == sizeT' && ptrdiffT == ptrdiffT' &&
      intptrT == intptrT' && uintptrT == uintptrT' && intmaxT == intmaxT' &&
      uintmaxT == uintmaxT' && wcharT == wcharT' && wintT == wintT' && char16T == char16T' &&
      char32T == char32T' && sigAtomicT == sigAtomicT' &&
      widths.all (fun n => intN n == intN' n && uintN n == uintN' n &&
        intFastN n == intFastN' n && uintFastN n == uintFastN' n) &&
      vaList == vaList' && compositeLayout == compositeLayout' && enumRule == enumRule' &&
      lockFreeSizes == lockFreeSizes' && atomicAlignSizes == atomicAlignSizes' &&
      syncCasSizes == syncCasSizes' &&
      biggestAlignment == biggestAlignment' && arrayObjectAlign == arrayObjectAlign' &&
      byteOrder == byteOrder' &&
      archMacros == archMacros' && gnuOnlyMacros == gnuOnlyMacros' && asm == asm' &&
      ccFlags == ccFlags'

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

/-- Whether the target is AArch64, whose floating arithmetic differs from
x86-64's in the NaNs it produces (`LeanCFrontend/Float/CView.lean`). -/
def isAArch64 (t : Target) : Bool := t.arch == "aarch64"

/-- The alignment GCC gives function types (`__alignof__` of a function
designator or type, and of the target of a function pointer), as
black-box tests of GCC find it: 1 byte on x86-64 and 4 on AArch64. -/
def functionAlign (t : Target) : Nat := if t.isAArch64 then 4 else 1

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
    | .bits _ w => if w < 8 then ⟨1, 1⟩ else if w < 16 then ⟨2, 2⟩ else if w < 32 then ⟨4, 4⟩
      else if w < 64 then ⟨8, 8⟩ else ⟨16, 16⟩
  pointer := ⟨8, 8⟩
  floatLayout
    | .float => ⟨4, 4⟩
    | .double => ⟨8, 8⟩
    | .longDouble => ⟨16, 16⟩
  floatFormat
    | .float => .binary32
    | .double => .binary64
    | .longDouble => .x87Extended
  complexLayout
    | .float => ⟨8, 4⟩
    | .double => ⟨16, 8⟩
    | .longDouble => ⟨32, 16⟩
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
  syncCasSizes := [1, 2, 4, 8]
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
  asm := .x86_64
  ccFlags := []

/-- AArch64 Linux (the AArch64 procedure call standard, AAPCS64, with the
LP64 data model, and glibc). It differs from x86-64 Linux in that plain
`char` and `wchar_t` are unsigned, `long double` is IEEE binary128 (still 16
bytes, 16-byte aligned), `__builtin_va_list` is the 32-byte AAPCS64
structure (not an array), and unnamed bit-fields count towards the
alignment of a composite (`CompositeLayoutRule.aapcs64`). Atomics of 1, 2, 4
and 8 bytes are lock-free; 16-byte ones go through `libatomic`, although
the `__sync_*` compare-and-swap exists for them. -/
def aarch64_linux : Target where
  name := "aarch64-linux"
  arch := "aarch64"
  intLayout
    | .bool | .char | .schar | .uchar => ⟨1, 1⟩
    | .short | .ushort => ⟨2, 2⟩
    | .int | .uint => ⟨4, 4⟩
    | .long | .ulong | .llong | .ullong => ⟨8, 8⟩
    | .int128 | .uint128 => ⟨16, 16⟩
    | .bits _ w => if w < 8 then ⟨1, 1⟩ else if w < 16 then ⟨2, 2⟩ else if w < 32 then ⟨4, 4⟩
      else if w < 64 then ⟨8, 8⟩ else ⟨16, 16⟩
  pointer := ⟨8, 8⟩
  floatLayout
    | .float => ⟨4, 4⟩
    | .double => ⟨8, 8⟩
    | .longDouble => ⟨16, 16⟩
  floatFormat
    | .float => .binary32
    | .double => .binary64
    | .longDouble => .binary128
  complexLayout
    | .float => ⟨8, 4⟩
    | .double => ⟨16, 8⟩
    | .longDouble => ⟨32, 16⟩
  charSigned := false
  sizeT := .ulong
  ptrdiffT := .long
  intptrT := .long
  uintptrT := .ulong
  intmaxT := .long
  uintmaxT := .ulong
  wcharT := .uint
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
  vaList := .aapcs64
  compositeLayout := .aapcs64
  enumRule := .gcc
  lockFreeSizes := [1, 2, 4, 8]
  -- As x86-64: aarch64-linux-gnu-gcc aligns `_Atomic` of a 1-, 2-, 4-, 8-
  -- or 16-byte type to its size, and keeps the alignment of other sizes.
  atomicAlignSizes := [1, 2, 4, 8, 16]
  syncCasSizes := [1, 2, 4, 8, 16]
  biggestAlignment := 16
  -- AAPCS64 has no minimum alignment for array objects: GCC aligns them by
  -- their type at -Os (it over-aligns them for speed at -O0 and -O2, which
  -- the ABI does not require; tests/staticdata/align.sh).
  arrayObjectAlign := (0, 1)
  byteOrder := .little
  -- The Armv8-A baseline (ACLE feature macros), as aarch64-linux-gnu-gcc
  -- defines them by default. Left out: the macros for features this
  -- frontend does not accept (`__fp16`: `__ARM_FP16_FORMAT_IEEE`,
  -- `__ARM_FP16_ARGS`; SVE and SME: `__ARM_NEON_SVE_BRIDGE`,
  -- `__ARM_STATE_ZA`, `__ARM_STATE_ZT0` and the `__arm_*` keyword macros)
  -- and the code-generation hints `__FP_FAST_FMA*`, which are the
  -- backend's to promise.
  archMacros := [
    ("__aarch64__", "1"), ("__AARCH64EL__", "1"), ("__AARCH64_CMODEL_SMALL__", "1"),
    ("__ARM_64BIT_STATE", "1"), ("__ARM_ARCH", "8"), ("__ARM_ARCH_8A", "1"),
    ("__ARM_ARCH_ISA_A64", "1"), ("__ARM_ARCH_PROFILE", "65"), ("__ARM_PCS_AAPCS64", "1"),
    ("__ARM_ALIGN_MAX_PWR", "28"), ("__ARM_ALIGN_MAX_STACK_PWR", "16"),
    ("__ARM_SIZEOF_MINIMAL_ENUM", "4"), ("__ARM_SIZEOF_WCHAR_T", "4"),
    ("__ARM_FEATURE_CLZ", "1"), ("__ARM_FEATURE_FMA", "1"), ("__ARM_FEATURE_IDIV", "1"),
    ("__ARM_FEATURE_NUMERIC_MAXMIN", "1"), ("__ARM_FEATURE_UNALIGNED", "1"),
    ("__ARM_FP", "14"), ("__ARM_NEON", "1"),
    ("__linux", "1"), ("__linux__", "1"), ("__gnu_linux__", "1"),
    ("__unix", "1"), ("__unix__", "1"), ("__ELF__", "1")]
  gnuOnlyMacros := [("linux", "1"), ("unix", "1")]
  asm := .aarch64
  ccFlags := []

/-- Whether `long double` has the representation of `double` (binary64,
with `double`'s size and alignment), as with GCC's `-mlong-double-64`. -/
def longDouble64 (t : Target) : Bool := t.floatFormat .longDouble == .binary64

/-- Whether the frontend has values of the floating kind `fk` on this
target: its format must be that of the kind's values in the frontend
(`Ast.FloatBits`): binary32 for `float`, binary64 for `double`, and for
`long double` binary64 (`longDouble64`), binary128 (AArch64) or the x87
extended format (x86-64, computed by `lean-hardware-float`'s x87 model,
`LeanCFrontend/Float/X87.lean`): every target's. -/
def floatSupported (t : Target) (fk : FloatKind) : Bool :=
  match fk, t.floatFormat fk with
  | .float, .binary32 | .double, .binary64 | .longDouble, .binary64 => true
  | .longDouble, .binary128 | .longDouble, .x87Extended => true
  | _, _ => false

/-- Whether `long double` has values in the frontend on this target
(`floatSupported`). -/
abbrev longDoubleValues (t : Target) : Bool := t.floatSupported .longDouble

/-- The target `t` with GCC's `-mlong-double-64`: `long double` is
binary64, 8 bytes with 8-byte alignment, like `double` (C11 6.2.5p10 only
requires its values to include those of `double`), and `long double
_Complex` is 16 bytes with 8-byte alignment. It remains a type of its own,
distinct from `double` for compatibility and `_Generic`. GCC defines
`__LONG_DOUBLE_64__` and needs `-mlong-double-64` (`ccFlags`); the
target's name gets the suffix `-ldbl64`. -/
def withLongDouble64 (t : Target) : Target :=
  { t with
    name := t.name ++ "-ldbl64"
    floatLayout := fun k => if k == .longDouble then ⟨8, 8⟩ else t.floatLayout k
    floatFormat := fun k => if k == .longDouble then .binary64 else t.floatFormat k
    complexLayout := fun k => if k == .longDouble then ⟨16, 8⟩ else t.complexLayout k
    archMacros := t.archMacros ++ [("__LONG_DOUBLE_64__", "1")]
    ccFlags := t.ccFlags ++ ["-mlong-double-64"] }

/-- x86-64 Linux with GCC's `-mlong-double-64` (`withLongDouble64`).
AArch64 has no such variant: GCC for AArch64 does not accept
`-mlong-double-64`. -/
def x86_64_linux_ldbl64 : Target := x86_64_linux.withLongDouble64

instance : Inhabited Target := ⟨x86_64_linux⟩

/-- The targets known to `--target`. -/
def all : List Target := [x86_64_linux, aarch64_linux, x86_64_linux_ldbl64]

def byName? (n : String) : Option Target := all.find? (·.name == n)

end Target

end LeanCFrontend
