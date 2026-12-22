/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import X86Float
import AArch64Float
import LeanCFrontend.Ast.Types
import LeanCFrontend.Float.X87
import LeanCFrontend.Float.Host

/-!
# Floating-point operations

PLAN.md: every floating-point computation uses `lean-hardware-float`. The
operations on `FloatBits` values here are the ones the interpreter, the
constant folder and the checker need, each a call of the library's C view
(C11 Annex F, default environment: round to nearest, ties to even, no
traps), `X86Float.C` for x86-64 and `AArch64Float.C` (FPCR = 0) for
AArch64, or of its architecture-independent specification.

The operations whose result can be a NaN take the architecture (`a64`,
true for AArch64): the targets differ in the NaN an invalid operation gives
(negative on x86-64, positive on AArch64) and in which NaN operand an
operation returns (the first on x86-64; on AArch64 the first signalling
one, quietened, else the first). Everything else (classification, sign
operations, comparison, conversion from and truncation to integers) is the
same on both.

The binary operations take two values of the same format. Values of
different formats (which no well-typed program gives, since every
conversion is explicit) give the first operand.

`long double` values: binary64 ones (`x86_64-linux-ldbl64`) are `double`
values. binary128 ones (AArch64) are computed by the library's generic
reference operations (`IEEEFloat.Ref`, proved equal to its specification
`IEEEFloat.Spec`) at the policy of GCC's binary128 arithmetic on AArch64
(`softFloat128Policy`). x87 extended ones (x86-64) are computed by the
library's x87 model through the operations `LeanCFrontend.Float.x87.add` and
the others (`LeanCFrontend/Float/X87.lean`): the C view `X86Float.C.LongDouble`,
the x87 instructions in the default environment. The sign operations change
the sign bit only, on every encoding, as `fchs`, `fabs` and `copysignl` do.
-/

namespace LeanCFrontend.Ast.FloatBits

open IEEEFloat (Format Policy Bits)
open LeanCFrontend.Float

/-! ## binary128 -/

/-- The quiet NaN with every fraction bit set and a clear sign, in format
`f`: the NaN GCC's binary128 arithmetic on AArch64 gives for an invalid
operation (`0.0L / 0.0L` is `0x7fffffffffffffffffffffffffffffff`; black-box
tests, `tests/longdouble`). -/
def softFloatDefaultNaN (f : Format) : Bits f :=
  BitVec.ofNat f.width ((2 ^ f.e - 1) * 2 ^ f.fracBits + (2 ^ f.fracBits - 1))

/-- The policy of GCC's binary128 `long double` arithmetic on AArch64,
which has no binary128 instructions (GCC calls its run-time library),
established by black-box tests (`tests/longdouble`): the A64 policy with
FPCR = 0 (round to nearest even, no flushing; of NaN operands the first
signalling one, quietened, else the first quiet one; a conversion keeps a
NaN's sign and the leading bits of its payload, quietened), except that the
NaN of an invalid operation is `softFloatDefaultNaN`. -/
def softFloat128Policy : Policy :=
  { AArch64Float.aarch64Policy {} with
    nan := { AArch64Float.nanRules false with defaultNaN := softFloatDefaultNaN } }

/-- The binary128 format. -/
abbrev q : Format := Format.binary128

/-! ## Classification and sign operations -/

/-- Whether `v` is a NaN. -/
def isNaN : FloatBits → Bool
  | binary32 b => (IEEEFloat.F32.ofBits b).isNaN
  | binary64 b => (IEEEFloat.F64.ofBits b).isNaN
  | x87Extended b => x87.isNaN b
  | binary128 b => IEEEFloat.Bits.isNaN (f := q) b

/-- Whether `v` is a signalling NaN (a NaN whose quiet bit, the most
significant bit of the trailing significand, is clear). -/
def isSNaN : FloatBits → Bool
  | binary32 b => (IEEEFloat.F32.ofBits b).isSNaN
  | binary64 b => (IEEEFloat.F64.ofBits b).isSNaN
  | x87Extended b => x87.isSNaN b
  | binary128 b => IEEEFloat.Bits.isSNaN (f := q) b

/-- Whether `v` is an infinity. -/
def isInf : FloatBits → Bool
  | binary32 b => (IEEEFloat.F32.ofBits b).isInf
  | binary64 b => (IEEEFloat.F64.ofBits b).isInf
  | x87Extended b => x87.isInf b
  | binary128 b => IEEEFloat.Bits.isInf (f := q) b

/-- Whether `v` is `+0` or `-0`. -/
def isZero : FloatBits → Bool
  | binary32 b => (IEEEFloat.F32.ofBits b).isZero
  | binary64 b => (IEEEFloat.F64.ofBits b).isZero
  | x87Extended b => x87.isZero b
  | binary128 b => IEEEFloat.Bits.isZero (f := q) b

/-- Whether `v` is finite (neither an infinity nor a NaN). -/
def isFinite : FloatBits → Bool
  | binary32 b => (IEEEFloat.F32.ofBits b).isFinite
  | binary64 b => (IEEEFloat.F64.ofBits b).isFinite
  | x87Extended b => x87.isFinite b
  | binary128 b => IEEEFloat.Bits.isFinite (f := q) b

/-- The sign bit (C's `signbit`), of zeros and NaNs too. -/
def signbit : FloatBits → Bool
  | binary32 b => X86Float.C.Single.signbit (.ofBits b)
  | binary64 b => X86Float.C.Double.signbit (.ofBits b)
  | x87Extended b => b.msb
  | binary128 b => IEEEFloat.Bits.sign (f := q) b

/-- `-v`: the sign bit flipped (C11 F.3), NaNs included. -/
def neg : FloatBits → FloatBits
  | binary32 b => binary32 ((X86Float.C.Single.neg (.ofBits b)).toBits)
  | binary64 b => binary64 ((X86Float.C.Double.neg (.ofBits b)).toBits)
  | x87Extended b => x87Extended (b ^^^ BitVec.ofNat 80 (2 ^ 79))
  | binary128 b => binary128 (IEEEFloat.Spec.neg q b)

/-- `fabs(v)`: the sign bit cleared. -/
def fabs : FloatBits → FloatBits
  | binary32 b => binary32 ((X86Float.C.Single.fabs (.ofBits b)).toBits)
  | binary64 b => binary64 ((X86Float.C.Double.fabs (.ofBits b)).toBits)
  | x87Extended b => x87Extended (b &&& BitVec.ofNat 80 (2 ^ 79 - 1))
  | binary128 b => binary128 (IEEEFloat.Spec.abs q b)

/-- `copysign(x, y)`: `x` with the sign bit of `y`, NaNs included. -/
def copysign : FloatBits → FloatBits → FloatBits
  | binary32 x, binary32 y => binary32 ((X86Float.C.Single.copysign (.ofBits x) (.ofBits y)).toBits)
  | binary64 x, binary64 y => binary64 ((X86Float.C.Double.copysign (.ofBits x) (.ofBits y)).toBits)
  | x87Extended x, x87Extended y =>
    x87Extended ((x &&& BitVec.ofNat 80 (2 ^ 79 - 1)) ||| (y &&& BitVec.ofNat 80 (2 ^ 79)))
  | binary128 x, binary128 y => binary128 (IEEEFloat.C.copysign (f := q) x y)
  | x, _ => x

/-- A NaN with its quiet bit set (sign and payload kept). -/
def quiet : FloatBits → FloatBits
  | binary32 b => binary32 (IEEEFloat.Bits.quiet (f := Format.binary32) b)
  | binary64 b => binary64 (IEEEFloat.Bits.quiet (f := Format.binary64) b)
  | x87Extended b => x87Extended (b ||| BitVec.ofNat 80 (2 ^ 62))
  | binary128 b => binary128 (IEEEFloat.Bits.quiet (f := q) b)

/-! ## Free results

`lean-hardware-float`'s C view states which results C permits for each
operation (`IEEEFloat.C.BinOp.Permitted` and the rest,
`IEEEFloat/C/Permitted.lean`). The exact operations (the sign operations
`-x`, `fabs`, `copysign` and `conj`, and a conversion to the operand's own
format) have exactly one permitted result for every operand, signalling
NaNs included (`UnOp.permitted_neg_iff`, `convertPermitted_self_iff`,
`CopysignPermitted`: they are quiet operations, IEEE 754-2019 §5.5.1). Any
other operation has more than one permitted result exactly when an
operand is a signalling NaN (every result is permitted, C11 F.2.1) or its
result is a NaN (any quiet NaN is permitted); otherwise its result is
forced (`isFree_false`). The interpreter reports a run that executes such
an operation (`docs/INTERP.md`, *Free floating results*). -/

/-- Whether an operation on `operands` with the result parts `results` has
a free result: the operation is not `exact`, and an operand is a
signalling NaN or a result part is a NaN. -/
def isFree (exact : Bool) (operands results : List FloatBits) : Bool :=
  !exact && (operands.any (·.isSNaN) || results.any (·.isNaN))

/-! ## Constants -/

/-- A signed zero in the format `fmt`. -/
def signedZero (fmt : FloatFormat) (neg : Bool) : FloatBits :=
  let z := zero fmt
  if neg then z.neg else z

/-- `+∞` in the format `fmt`. -/
def posInf : FloatFormat → FloatBits
  | .binary32 => binary32 (IEEEFloat.encode (f := Format.binary32) (.inf false))
  | .binary64 => binary64 (IEEEFloat.encode (f := Format.binary64) (.inf false))
  | .x87Extended => x87Extended (BitVec.ofNat 80 (0x7fff * 2 ^ 64 + 2 ^ 63))
  | .binary128 => binary128 (IEEEFloat.encode (f := q) (.inf false))

/-- A signed infinity in the format `fmt`. -/
def inf (fmt : FloatFormat) (neg : Bool) : FloatBits :=
  let i := posInf fmt
  if neg then i.neg else i

/-- The positive quiet NaN with an empty payload in the format `fmt`. -/
def posQNaN : FloatFormat → FloatBits
  | .binary32 => binary32 (IEEEFloat.encode (f := Format.binary32)
      (.nan false (IEEEFloat.Value.quietBit Format.binary32)))
  | .binary64 => binary64 (IEEEFloat.encode (f := Format.binary64)
      (.nan false (IEEEFloat.Value.quietBit Format.binary64)))
  | .x87Extended => x87Extended (BitVec.ofNat 80 (0x7fff * 2 ^ 64 + 2 ^ 63 + 2 ^ 62))
  | .binary128 => binary128 (IEEEFloat.encode (f := q) (.nan false (IEEEFloat.Value.quietBit q)))

/-- The quiet NaN with an empty payload and the given sign, in the format
`fmt`. -/
def qNaN (fmt : FloatFormat) (neg : Bool) : FloatBits :=
  let n := posQNaN fmt
  if neg then n.neg else n

/-! ## Arithmetic (C11 F.3), through the target's C view -/

/-- `x + y`. -/
def add (a64 : Bool) : FloatBits → FloatBits → FloatBits
  | binary32 x, binary32 y =>
    binary32 (if a64 then (AArch64Float.C.Single.add (.ofBits x) (.ofBits y)).toBits
      else (X86Float.C.Single.add (.ofBits x) (.ofBits y)).toBits)
  | binary64 x, binary64 y =>
    binary64 (if a64 then (AArch64Float.C.Double.add (.ofBits x) (.ofBits y)).toBits
      else (X86Float.C.Double.add (.ofBits x) (.ofBits y)).toBits)
  | x87Extended x, x87Extended y => x87Extended (x87.add x y)
  | binary128 x, binary128 y => binary128 (IEEEFloat.Ref.add softFloat128Policy q .nearestEven x y).1
  | x, _ => x

/-- `x - y`. -/
def sub (a64 : Bool) : FloatBits → FloatBits → FloatBits
  | binary32 x, binary32 y =>
    binary32 (if a64 then (AArch64Float.C.Single.sub (.ofBits x) (.ofBits y)).toBits
      else (X86Float.C.Single.sub (.ofBits x) (.ofBits y)).toBits)
  | binary64 x, binary64 y =>
    binary64 (if a64 then (AArch64Float.C.Double.sub (.ofBits x) (.ofBits y)).toBits
      else (X86Float.C.Double.sub (.ofBits x) (.ofBits y)).toBits)
  | x87Extended x, x87Extended y => x87Extended (x87.sub x y)
  | binary128 x, binary128 y => binary128 (IEEEFloat.Ref.sub softFloat128Policy q .nearestEven x y).1
  | x, _ => x

/-- `x * y`. -/
def mul (a64 : Bool) : FloatBits → FloatBits → FloatBits
  | binary32 x, binary32 y =>
    binary32 (if a64 then (AArch64Float.C.Single.mul (.ofBits x) (.ofBits y)).toBits
      else (X86Float.C.Single.mul (.ofBits x) (.ofBits y)).toBits)
  | binary64 x, binary64 y =>
    binary64 (if a64 then (AArch64Float.C.Double.mul (.ofBits x) (.ofBits y)).toBits
      else (X86Float.C.Double.mul (.ofBits x) (.ofBits y)).toBits)
  | x87Extended x, x87Extended y => x87Extended (x87.mul x y)
  | binary128 x, binary128 y => binary128 (IEEEFloat.Ref.mul softFloat128Policy q .nearestEven x y).1
  | x, _ => x

/-- `x / y`. -/
def div (a64 : Bool) : FloatBits → FloatBits → FloatBits
  | binary32 x, binary32 y =>
    binary32 (if a64 then (AArch64Float.C.Single.div (.ofBits x) (.ofBits y)).toBits
      else (X86Float.C.Single.div (.ofBits x) (.ofBits y)).toBits)
  | binary64 x, binary64 y =>
    binary64 (if a64 then (AArch64Float.C.Double.div (.ofBits x) (.ofBits y)).toBits
      else (X86Float.C.Double.div (.ofBits x) (.ofBits y)).toBits)
  | x87Extended x, x87Extended y => x87Extended (x87.div x y)
  | binary128 x, binary128 y => binary128 (IEEEFloat.Ref.div softFloat128Policy q .nearestEven x y).1
  | x, _ => x

/-- `fma(x, y, z)`: `x × y + z` rounded once. -/
def fma (a64 : Bool) : FloatBits → FloatBits → FloatBits → FloatBits
  | binary32 x, binary32 y, binary32 z =>
    binary32 (if a64 then (AArch64Float.C.Single.fma (.ofBits x) (.ofBits y) (.ofBits z)).toBits
      else (X86Float.C.Single.fma (.ofBits x) (.ofBits y) (.ofBits z)).toBits)
  | binary64 x, binary64 y, binary64 z =>
    binary64 (if a64 then (AArch64Float.C.Double.fma (.ofBits x) (.ofBits y) (.ofBits z)).toBits
      else (X86Float.C.Double.fma (.ofBits x) (.ofBits y) (.ofBits z)).toBits)
  | x87Extended x, x87Extended y, x87Extended z => x87Extended (x87.fma x y z)
  | binary128 x, binary128 y, binary128 z =>
    binary128 (IEEEFloat.Ref.fma softFloat128Policy q .nearestEven x y z).1
  | x, _, _ => x

/-- `sqrt(x)`. -/
def sqrt (a64 : Bool) : FloatBits → FloatBits
  | binary32 x => binary32 (if a64 then (AArch64Float.C.Single.sqrt (.ofBits x)).toBits
    else (X86Float.C.Single.sqrt (.ofBits x)).toBits)
  | binary64 x => binary64 (if a64 then (AArch64Float.C.Double.sqrt (.ofBits x)).toBits
    else (X86Float.C.Double.sqrt (.ofBits x)).toBits)
  | x87Extended x => x87Extended (x87.sqrt x)
  | binary128 x => binary128 (IEEEFloat.Ref.sqrt softFloat128Policy q .nearestEven x).1

/-! ## Comparison -/

/-- The IEEE order of `x` and `y`: `none` when unordered (either is a NaN);
`-0` and `+0` are equal. -/
def compare? : FloatBits → FloatBits → Option Ordering
  | binary32 x, binary32 y => ofCmp (X86Float.F32.cmp (.ofBits x) (.ofBits y))
  | binary64 x, binary64 y => ofCmp (X86Float.F64.cmp (.ofBits x) (.ofBits y))
  | x87Extended x, x87Extended y => ofCmp (x87.cmp x y)
  | binary128 x, binary128 y => ofCmp (IEEEFloat.Ref.cmp q x y)
  | _, _ => none
where
  ofCmp : IEEEFloat.Spec.Cmp → Option Ordering
    | .lt => some .lt
    | .eq => some .eq
    | .gt => some .gt
    | .unordered => none

/-! ## Conversions -/

/-- The library's format of an IEEE format (binary32 for the x87 one,
which is not an IEEE interchange format and is converted by the x87
model). -/
def ieeeFormat : FloatFormat → Format
  | .binary32 => Format.binary32
  | .binary64 => Format.binary64
  | .binary128 => q
  | .x87Extended => Format.binary32

/-- A binary128 value converted to the IEEE format `dst`. -/
def ofQuad (dst : FloatFormat) (b : BitVec 128) : FloatBits :=
  match dst with
  | .binary32 => binary32 (IEEEFloat.Ref.convert softFloat128Policy .nearestEven q Format.binary32 b).1
  | .binary64 => binary64 (IEEEFloat.Ref.convert softFloat128Policy .nearestEven q Format.binary64 b).1
  | .binary128 => binary128 b
  | .x87Extended => x87Extended (x87.ofBinary128 b)

/-- `v` converted to the format `fmt` (C11 6.3.1.5): exact when widening,
rounded when narrowing; a NaN keeps its sign and the leading bits of its
payload, quietened. A conversion to the value's own format is the value. -/
def convert (a64 : Bool) (fmt : FloatFormat) (v : FloatBits) : FloatBits :=
  match fmt, v with
  | .binary32, binary64 b =>
    binary32 (if a64 then (AArch64Float.C.Double.toFloat (.ofBits b)).toBits
      else (X86Float.C.Double.toFloat (.ofBits b)).toBits)
  | .binary64, binary32 b =>
    binary64 (if a64 then (AArch64Float.C.Single.toDouble (.ofBits b)).toBits
      else (X86Float.C.Single.toDouble (.ofBits b)).toBits)
  | .binary128, binary32 b =>
    binary128 (IEEEFloat.Ref.convert softFloat128Policy .nearestEven Format.binary32 q b).1
  | .binary128, binary64 b =>
    binary128 (IEEEFloat.Ref.convert softFloat128Policy .nearestEven Format.binary64 q b).1
  | .binary32, binary128 b | .binary64, binary128 b => ofQuad fmt b
  | .x87Extended, binary32 b => x87Extended (x87.ofBinary32 b)
  | .x87Extended, binary64 b => x87Extended (x87.ofBinary64 b)
  | .x87Extended, binary128 b => x87Extended (x87.ofBinary128 b)
  | .binary32, x87Extended b => binary32 (x87.toBinary32 b)
  | .binary64, x87Extended b => binary64 (x87.toBinary64 b)
  | .binary128, x87Extended b => binary128 (x87.toBinary128 b)
  | _, v => v

/-- The integer `n` converted to the format `fmt` (C11 6.3.1.4p2),
rounded to nearest, correctly whatever its magnitude (an `__int128` too). -/
def ofInt (fmt : FloatFormat) (n : Int) : FloatBits :=
  let small := -2 ^ 63 ≤ n && n < 2 ^ 63
  match fmt with
  | .binary32 =>
    binary32 (if small then (X86Float.C.Single.ofInt64 (.ofBitVec (BitVec.ofInt 64 n))).toBits
      else (IEEEFloat.Ref.ofInt X86Float.x86Policy Format.binary32 .nearestEven n).1)
  | .binary64 =>
    binary64 (if small then (X86Float.C.Double.ofInt64 (.ofBitVec (BitVec.ofInt 64 n))).toBits
      else (IEEEFloat.Ref.ofInt X86Float.x86Policy Format.binary64 .nearestEven n).1)
  | .x87Extended => x87Extended (x87.ofInt n)
  | .binary128 => binary128 (IEEEFloat.Ref.ofInt softFloat128Policy q .nearestEven n).1

/-- `v` truncated toward zero (C11 6.3.1.4p1), when that is in `[lo, hi]`;
`none` for infinities, NaNs and values out of range, where C leaves the
conversion undefined. This is the library's integer implementation of its
specification `IEEEFloat.Spec.toInt?` (`IEEEFloat.Ref.toInt?_eq_spec`), for x87
extended of `X86Float.X87.toInt?` (`toInt?_eq_spec`). -/
def toInt? (lo hi : Int) : FloatBits → Option Int
  | binary32 b => IEEEFloat.Ref.toInt? Format.binary32 lo hi b
  | binary64 b => IEEEFloat.Ref.toInt? Format.binary64 lo hi b
  | x87Extended b => x87.toInt? lo hi b
  | binary128 b => IEEEFloat.Ref.toInt? q lo hi b

/-- The exact value of a finite `v` as `(-1)^s × m × 2^e`: its sign, integer
significand and exponent; `none` for infinities and NaNs. -/
def toSigExp? : FloatBits → Option (Bool × Nat × Int)
  | binary32 b => go (IEEEFloat.decode (f := Format.binary32) b)
  | binary64 b => go (IEEEFloat.decode (f := Format.binary64) b)
  | x87Extended b => x87.toSigExp? b
  | binary128 b => go (IEEEFloat.decode (f := q) b)
where
  go {f : Format} (v : IEEEFloat.Value f) : Option (Bool × Nat × Int) :=
    match v with
    | .finite s .. => some (s, v.sig, v.qexp)
    | _ => none

/-- `v` truncated toward zero (C11 6.3.1.4p1), whatever its magnitude;
`none` for infinities and NaNs. -/
def trunc? : FloatBits → Option Int
  | binary32 b => go (IEEEFloat.decode (f := Format.binary32) b)
  | binary64 b => go (IEEEFloat.decode (f := Format.binary64) b)
  | x87Extended b => (x87.toSigExp? b).map fun (s, m, e) =>
    let t : Int := if e ≥ 0 then (m * 2 ^ e.toNat : Nat) else (m / 2 ^ (-e).toNat : Nat)
    if s then -t else t
  | binary128 b => go (IEEEFloat.decode (f := q) b)
where
  go {f : Format} (v : IEEEFloat.Value f) : Option Int :=
    match v with
    | .finite .. => some (IEEEFloat.Ref.truncate f v)
    | _ => none

/-- The exact value of a finite `v`; `none` for infinities and NaNs. -/
def toRat? : FloatBits → Option Rat
  | binary32 b => (IEEEFloat.F32.ofBits b).toRat?
  | binary64 b => (IEEEFloat.F64.ofBits b).toRat?
  | x87Extended b => (x87.toSigExp? b).map fun (s, m, e) =>
    let mag : Rat := (m : Rat) * (2 : Rat) ^ e
    if s then -mag else mag
  | binary128 b => IEEEFloat.Bits.toRat? (f := q) b

/-! ## Rounding to an integral value -/

/-- `v` rounded to an integral value of its own format in the direction
`rm` (IEEE 754's `roundToIntegral`; C11 7.12.9: `floor` is `.down`, `ceil`
`.up`, `trunc` `.towardZero`, `round` `.nearestAway`, `rint` the current
mode), and whether the result differs from `v` (inexact). A finite `v`,
`(-1)^s × m × 2^e`, is unchanged when `e ≥ 0`; otherwise `m / 2^-e` is
rounded to an integer by the library's `IEEEFloat.Ref.roundDiv`, which is
converted back (`ofInt`, exactly: it has at most the bits of `m`) with the
sign of `v`, so that `ceil(-0.5)` is `-0`. An infinity, a NaN and an x87
encoding outside the model are given as `v + v` (an infinity unchanged, a
NaN quietened, an unsupported encoding the default NaN), as the arithmetic
of the target gives them. -/
def roundIntegral (a64 : Bool) (rm : IEEEFloat.RoundingMode) (v : FloatBits) : FloatBits × Bool :=
  match v.toSigExp? with
  | none => (add a64 v v, false)
  | some (s, m, e) =>
    if 0 ≤ e then (v, false) else
    let (n, inexact) := IEEEFloat.Ref.roundDiv rm s m (2 ^ (-e).toNat)
    ((ofInt v.format (n : Int)).copysign v, inexact)

/-- `toInt?` is the library's specification of truncation: for the IEEE
formats `IEEEFloat.Spec.toInt?`, for x87 extended the x87 model's
specification form `X86Float.X87.toInt?` (the truncation of the operand's
value; `none` for an unsupported encoding). -/
theorem toInt?_eq_spec (lo hi : Int) (v : FloatBits) :
    v.toInt? lo hi = match v with
      | binary32 b => IEEEFloat.Spec.toInt? Format.binary32 lo hi b
      | binary64 b => IEEEFloat.Spec.toInt? Format.binary64 lo hi b
      | x87Extended b => X86Float.X87.toInt? lo hi b
      | binary128 b => IEEEFloat.Spec.toInt? q lo hi b := by
  cases v
  · exact IEEEFloat.Ref.toInt?_eq_spec _ _ _ _
  · exact IEEEFloat.Ref.toInt?_eq_spec _ _ _ _
  · exact X86Float.X87.Ref.toInt?_eq_spec _ _ _
  · exact IEEEFloat.Ref.toInt?_eq_spec _ _ _ _

/-- The result of `toInt?` is in `[lo, hi]`, in every format. -/
theorem toInt?_range {lo hi : Int} {v : FloatBits} {r : Int} (h : v.toInt? lo hi = some r) :
    lo ≤ r ∧ r ≤ hi := by
  cases v with
  | x87Extended b =>
    have h' : x87.toInt? lo hi b = some r := h
    delta x87.toInt? at h'
    exact X86Float.X87.Fast.toInt?_range h'
  | _ =>
    rw [toInt?_eq_spec] at h
    simp only [IEEEFloat.Spec.toInt?] at h
    split at h
    · split at h
      · rename_i hr; simp at h; subst h; exact hr
      · simp at h
    · simp at h

end LeanCFrontend.Ast.FloatBits
