/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import IEEEFloat

/-!
# The x87 extended interface

`long double` on x86-64 is the x87 80-bit extended format: bit 79 the
sign, bits 78–64 the biased exponent (bias 16383), bit 63 the explicit
integer bit, bits 62–0 the fraction. GCC computes with it on the x87 unit
under Linux's default precision control (64-bit significand, round to
nearest even). Its model belongs to `lean-hardware-float` (its issue #57);
the frontend never computes with x87 values itself. Every x87 computation
the frontend needs (`CFrontend/Float/CView.lean`, the literal conversion,
and through them the interpreter, the constant folder and the checker) goes
through the one structure `X87Model` below, so that the library's model
plugs in by defining `x87` and setting `Target.x87Values`.

Until the library provides it, `x87` is `X87Model.unavailable`, whose
operations are placeholders that nothing reaches: `Target.x87Values` is
`false`, so `Target.floatSupported` is false for an x87 `long double`, the
elaborator rejects its values (`unsupported.long-double`), the checker
refuses them, and no `FloatBits.x87Extended` value reaches an operation.

Each field is stated as the library is asked to provide it; "rounded" means
correctly rounded to the 64-bit significand and the format's exponent range
(subnormals included), to nearest with ties to even, as the x87 unit rounds
under the default precision and rounding control; NaN results follow the
x87 unit's rules (an invalid operation gives the negative quiet "real
indefinite" `0xffff_c000000000000000`; of NaN operands, the larger
significand, quietened). Unsupported encodings (pseudo-NaNs, pseudo-
infinities, unnormals) are invalid operands, as on the x87 unit.
-/

namespace CFrontend.Float

/-- An x87 extended bit pattern. -/
abbrev X87Bits := BitVec 80

/-- The operations on x87 extended values the frontend needs. -/
structure X87Model where
  /-- Classification (an unsupported encoding is a NaN for `isNaN`, as the
  x87 unit's `fxam` treats it as one an operation rejects). -/
  isNaN : X87Bits → Bool
  isSNaN : X87Bits → Bool
  isInf : X87Bits → Bool
  isZero : X87Bits → Bool
  isFinite : X87Bits → Bool
  /-- `x + y`, `x - y`, `x * y`, `x / y`, `sqrt x` and `fma x y z` (one
  rounding), rounded. -/
  add : X87Bits → X87Bits → X87Bits
  sub : X87Bits → X87Bits → X87Bits
  mul : X87Bits → X87Bits → X87Bits
  div : X87Bits → X87Bits → X87Bits
  sqrt : X87Bits → X87Bits
  fma : X87Bits → X87Bits → X87Bits → X87Bits
  /-- The IEEE order of `x` and `y` (`unordered` if either is a NaN). -/
  cmp : X87Bits → X87Bits → IEEEFloat.Spec.Cmp
  /-- Exact conversions from binary32 and binary64 (`fld`), and the rounded
  one from binary128. -/
  ofBinary32 : BitVec 32 → X87Bits
  ofBinary64 : BitVec 64 → X87Bits
  ofBinary128 : BitVec 128 → X87Bits
  /-- Rounded conversions to binary32 and binary64 (`fstp`), and the exact
  one to binary128. -/
  toBinary32 : X87Bits → BitVec 32
  toBinary64 : X87Bits → BitVec 64
  toBinary128 : X87Bits → BitVec 128
  /-- An integer, of any magnitude (an `__int128` too), rounded. -/
  ofInt : Int → X87Bits
  /-- The value truncated toward zero, when that is in `[lo, hi]`; `none`
  for NaNs, infinities and values out of range. (The frontend keeps only
  results in `[lo, hi]`, `FloatBits.toInt?`, so that its own range facts
  assume nothing of the model.) -/
  toInt? : Int → Int → X87Bits → Option Int
  /-- The exact value of a finite value as `(-1)^s × m × 2^e`; `none` for
  infinities, NaNs and unsupported encodings. -/
  toSigExp? : X87Bits → Option (Bool × Nat × Int)
  /-- The rounding of the exact value `m × 10^e` (a decimal literal) and
  `m × 2^e` (a hexadecimal one), with whether it overflowed to an infinity
  and whether a nonzero value rounded to zero. -/
  ofDecimal : Nat → Int → X87Bits × Bool × Bool
  ofHex : Nat → Int → X87Bits × Bool × Bool
  /-- The rounding of the exact value `n / d` (`d > 0`), positive. -/
  ofRatio : Nat → Nat → X87Bits

/-- The placeholder model, used until `lean-hardware-float` provides the
x87 one: never reached (see the module documentation). -/
def X87Model.unavailable : X87Model where
  isNaN _ := false
  isSNaN _ := false
  isInf _ := false
  isZero b := b == 0
  isFinite _ := true
  add x _ := x
  sub x _ := x
  mul x _ := x
  div x _ := x
  sqrt x := x
  fma x _ _ := x
  cmp _ _ := .unordered
  ofBinary32 _ := 0
  ofBinary64 _ := 0
  ofBinary128 _ := 0
  toBinary32 _ := 0
  toBinary64 _ := 0
  toBinary128 _ := 0
  ofInt _ := 0
  toInt? _ _ _ := none
  toSigExp? _ := none
  ofDecimal _ _ := (0, false, false)
  ofHex _ _ := (0, false, false)
  ofRatio _ _ := 0

/-- The x87 model the frontend uses: `X87Model.unavailable` until
`lean-hardware-float` provides one (and `Target.x87Values` is set). -/
def x87 : X87Model := X87Model.unavailable

end CFrontend.Float
