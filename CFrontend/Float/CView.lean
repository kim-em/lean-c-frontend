/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import X86Float
import AArch64Float
import CFrontend.Ast.Types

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
-/

namespace CFrontend.Ast.FloatBits

open IEEEFloat (Format)

/-! ## Classification and sign operations -/

/-- Whether `v` is a NaN. -/
def isNaN : FloatBits → Bool
  | binary32 b => X86Float.F32.isNaN b
  | binary64 b => X86Float.F64.isNaN b

/-- Whether `v` is a signalling NaN (a NaN whose quiet bit, the most
significant bit of the trailing significand, is clear). -/
def isSNaN : FloatBits → Bool
  | binary32 b => X86Float.F32.isSNaN b
  | binary64 b => X86Float.F64.isSNaN b

/-- Whether `v` is an infinity. -/
def isInf : FloatBits → Bool
  | binary32 b => X86Float.F32.isInf b
  | binary64 b => X86Float.F64.isInf b

/-- Whether `v` is `+0` or `-0`. -/
def isZero : FloatBits → Bool
  | binary32 b => X86Float.F32.isZero b
  | binary64 b => X86Float.F64.isZero b

/-- Whether `v` is finite (neither an infinity nor a NaN). -/
def isFinite : FloatBits → Bool
  | binary32 b => X86Float.F32.isFinite b
  | binary64 b => X86Float.F64.isFinite b

/-- The sign bit (C's `signbit`), of zeros and NaNs too. -/
def signbit : FloatBits → Bool
  | binary32 b => X86Float.C.Single.signbit b
  | binary64 b => X86Float.C.Double.signbit b

/-- `-v`: the sign bit flipped (C11 F.3), NaNs included. -/
def neg : FloatBits → FloatBits
  | binary32 b => binary32 (X86Float.C.Single.neg b)
  | binary64 b => binary64 (X86Float.C.Double.neg b)

/-- `fabs(v)`: the sign bit cleared. -/
def fabs : FloatBits → FloatBits
  | binary32 b => binary32 (X86Float.C.Single.fabs b)
  | binary64 b => binary64 (X86Float.C.Double.fabs b)

/-- `copysign(x, y)`: `x` with the sign bit of `y`, NaNs included. -/
def copysign : FloatBits → FloatBits → FloatBits
  | binary32 x, binary32 y => binary32 (X86Float.C.Single.copysign x y)
  | binary64 x, binary64 y => binary64 (X86Float.C.Double.copysign x y)
  | x, _ => x

/-- A NaN with its quiet bit set (sign and payload kept). -/
def quiet : FloatBits → FloatBits
  | binary32 b => binary32 (IEEEFloat.Bits.quiet (f := Format.binary32) b)
  | binary64 b => binary64 (IEEEFloat.Bits.quiet (f := Format.binary64) b)

/-! ## Free results

`lean-hardware-float`'s C view states which results C permits for each
operation (`IEEEFloat.C.BinOp.Permitted` and the rest,
`IEEEFloat/C/Permitted.lean`). An operation has more than one permitted
result exactly when an operand is a signalling NaN (every result is
permitted, C11 F.2.1), or when it is not one of the exact operations (the
sign operations `-x`, `fabs`, `copysign`, and a conversion to the
operand's own format) and its result is a NaN (any quiet NaN is
permitted); otherwise its result is forced (`isFree_false`). The
interpreter reports a run that executes such an operation
(`docs/INTERP.md`, *Free floating results*). -/

/-- Whether an operation on `operands` with the result parts `results` has
a free result: an operand is a signalling NaN, or the operation is not
`exact` and a result part is a NaN. -/
def isFree (exact : Bool) (operands results : List FloatBits) : Bool :=
  operands.any (·.isSNaN) || (!exact && results.any (·.isNaN))

/-! ## Constants -/

/-- A signed zero in the format of `fk` (binary32 for `float`, binary64
otherwise). -/
def signedZero (fk : FloatKind) (neg : Bool) : FloatBits :=
  let z := zero fk
  if neg then z.neg else z

/-- A signed infinity in the format of `fk`. -/
def inf (fk : FloatKind) (neg : Bool) : FloatBits :=
  let i := match fk with
    | .float => binary32 (IEEEFloat.encode (f := Format.binary32) (.inf false))
    | _ => binary64 (IEEEFloat.encode (f := Format.binary64) (.inf false))
  if neg then i.neg else i

/-- The quiet NaN with an empty payload and the given sign, in the format
of `fk`. -/
def qNaN (fk : FloatKind) (neg : Bool) : FloatBits :=
  let n := match fk with
    | .float => binary32 (IEEEFloat.encode (f := Format.binary32)
        (.nan false (IEEEFloat.Value.quietBit Format.binary32)))
    | _ => binary64 (IEEEFloat.encode (f := Format.binary64)
        (.nan false (IEEEFloat.Value.quietBit Format.binary64)))
  if neg then n.neg else n

/-! ## Arithmetic (C11 F.3), through the target's C view -/

/-- `x + y`. -/
def add (a64 : Bool) : FloatBits → FloatBits → FloatBits
  | binary32 x, binary32 y =>
    binary32 (if a64 then AArch64Float.C.Single.add x y else X86Float.C.Single.add x y)
  | binary64 x, binary64 y =>
    binary64 (if a64 then AArch64Float.C.Double.add x y else X86Float.C.Double.add x y)
  | x, _ => x

/-- `x - y`. -/
def sub (a64 : Bool) : FloatBits → FloatBits → FloatBits
  | binary32 x, binary32 y =>
    binary32 (if a64 then AArch64Float.C.Single.sub x y else X86Float.C.Single.sub x y)
  | binary64 x, binary64 y =>
    binary64 (if a64 then AArch64Float.C.Double.sub x y else X86Float.C.Double.sub x y)
  | x, _ => x

/-- `x * y`. -/
def mul (a64 : Bool) : FloatBits → FloatBits → FloatBits
  | binary32 x, binary32 y =>
    binary32 (if a64 then AArch64Float.C.Single.mul x y else X86Float.C.Single.mul x y)
  | binary64 x, binary64 y =>
    binary64 (if a64 then AArch64Float.C.Double.mul x y else X86Float.C.Double.mul x y)
  | x, _ => x

/-- `x / y`. -/
def div (a64 : Bool) : FloatBits → FloatBits → FloatBits
  | binary32 x, binary32 y =>
    binary32 (if a64 then AArch64Float.C.Single.div x y else X86Float.C.Single.div x y)
  | binary64 x, binary64 y =>
    binary64 (if a64 then AArch64Float.C.Double.div x y else X86Float.C.Double.div x y)
  | x, _ => x

/-- `fma(x, y, z)`: `x × y + z` rounded once. -/
def fma (a64 : Bool) : FloatBits → FloatBits → FloatBits → FloatBits
  | binary32 x, binary32 y, binary32 z =>
    binary32 (if a64 then AArch64Float.C.Single.fma x y z else X86Float.C.Single.fma x y z)
  | binary64 x, binary64 y, binary64 z =>
    binary64 (if a64 then AArch64Float.C.Double.fma x y z else X86Float.C.Double.fma x y z)
  | x, _, _ => x

/-- `sqrt(x)`. -/
def sqrt (a64 : Bool) : FloatBits → FloatBits
  | binary32 x => binary32 (if a64 then AArch64Float.C.Single.sqrt x else X86Float.C.Single.sqrt x)
  | binary64 x => binary64 (if a64 then AArch64Float.C.Double.sqrt x else X86Float.C.Double.sqrt x)

/-! ## Comparison -/

/-- The IEEE order of `x` and `y`: `none` when unordered (either is a NaN);
`-0` and `+0` are equal. -/
def compare? : FloatBits → FloatBits → Option Ordering
  | binary32 x, binary32 y => ofCmp (X86Float.F32.cmp x y)
  | binary64 x, binary64 y => ofCmp (X86Float.F64.cmp x y)
  | _, _ => none
where
  ofCmp : IEEEFloat.Spec.Cmp → Option Ordering
    | .lt => some .lt
    | .eq => some .eq
    | .gt => some .gt
    | .unordered => none

/-! ## Conversions -/

/-- `v` converted to the format of `fk` (C11 6.3.1.5; binary64 for
`double` and `long double`, the only `long double` format with values):
exact when widening, rounded when narrowing; a NaN keeps its sign and the leading bits
of its payload, quietened. -/
def convert (a64 : Bool) (fk : FloatKind) (v : FloatBits) : FloatBits :=
  match fk, v with
  | .float, binary64 b =>
    binary32 (if a64 then AArch64Float.C.Double.toFloat b else X86Float.C.Double.toFloat b)
  | .double, binary32 b | .longDouble, binary32 b =>
    binary64 (if a64 then AArch64Float.C.Single.toDouble b else X86Float.C.Single.toDouble b)
  | _, v => v

/-- The integer `n` converted to the format of `fk` (C11 6.3.1.4p2),
rounded to nearest. -/
def ofInt (fk : FloatKind) (n : Int) : FloatBits :=
  let small := -2 ^ 63 ≤ n && n < 2 ^ 63
  match fk with
  | .float =>
    binary32 (if small then X86Float.C.Single.ofInt64 (BitVec.ofInt 64 n)
      else (IEEEFloat.Ref.ofInt X86Float.x86Policy Format.binary32 .nearestEven n).1)
  | _ =>
    binary64 (if small then X86Float.C.Double.ofInt64 (BitVec.ofInt 64 n)
      else (IEEEFloat.Ref.ofInt X86Float.x86Policy Format.binary64 .nearestEven n).1)

/-- `v` truncated toward zero (C11 6.3.1.4p1), when that is in `[lo, hi]`;
`none` for infinities, NaNs and values out of range, where C leaves the
conversion undefined. This is the library's integer implementation of its
specification `IEEEFloat.Spec.toInt?` (`IEEEFloat.Ref.toInt?_eq`). -/
def toInt? (lo hi : Int) : FloatBits → Option Int
  | binary32 b => IEEEFloat.Ref.toInt? Format.binary32 lo hi b
  | binary64 b => IEEEFloat.Ref.toInt? Format.binary64 lo hi b

/-- `v` truncated toward zero (C11 6.3.1.4p1), whatever its magnitude;
`none` for infinities and NaNs. -/
def trunc? : FloatBits → Option Int
  | binary32 b => go (IEEEFloat.decode (f := Format.binary32) b)
  | binary64 b => go (IEEEFloat.decode (f := Format.binary64) b)
where
  go {f : Format} (v : IEEEFloat.Value f) : Option Int :=
    match v with
    | .finite .. => some (IEEEFloat.Ref.truncate f v)
    | _ => none

/-- The exact value of a finite `v`; `none` for infinities and NaNs. -/
def toRat? : FloatBits → Option Rat
  | binary32 b => X86Float.F32.toRat? b
  | binary64 b => X86Float.F64.toRat? b

/-- The exact value of a finite `v` as `(-1)^s × m × 2^e`: its sign, integer
significand and exponent; `none` for infinities and NaNs. -/
def toSigExp? : FloatBits → Option (Bool × Nat × Int)
  | binary32 b => go (IEEEFloat.decode (f := Format.binary32) b)
  | binary64 b => go (IEEEFloat.decode (f := Format.binary64) b)
where
  go {f : Format} (v : IEEEFloat.Value f) : Option (Bool × Nat × Int) :=
    match v with
    | .finite s .. => some (s, v.sig, v.qexp)
    | _ => none

/-- `toInt?` is the library's specification of truncation. -/
theorem toInt?_eq_spec (lo hi : Int) (v : FloatBits) :
    v.toInt? lo hi = match v with
      | binary32 b => IEEEFloat.Spec.toInt? Format.binary32 lo hi b
      | binary64 b => IEEEFloat.Spec.toInt? Format.binary64 lo hi b := by
  cases v <;> exact IEEEFloat.Ref.toInt?_eq _ _ _ _

end CFrontend.Ast.FloatBits

