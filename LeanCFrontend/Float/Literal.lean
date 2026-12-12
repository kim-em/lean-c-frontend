/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/

/-!
# Floating literal conversion (temporary)

PLAN.md: every floating-point computation uses `lean-x86-float`; until it
provides literal conversion, this single module is the temporary
implementation, to be replaced by it.

A literal's exact value is a positive rational `num / den`. It is rounded to
the nearest representable value of an IEEE 754 binary format, ties to even,
in exact integer arithmetic. Values beyond the largest finite value round
to infinity.
-/

namespace LeanCFrontend.Float

structure Format where
  /-- Precision, including the implicit bit. -/
  precision : Nat
  /-- Width of the exponent field. -/
  expBits : Nat
  deriving Repr, BEq

def binary32 : Format := ⟨24, 8⟩
def binary64 : Format := ⟨53, 11⟩

namespace Format
def bias (f : Format) : Nat := 2 ^ (f.expBits - 1) - 1
/-- The exponent of the smallest normal value. -/
def emin (f : Format) : Int := 1 - (f.bias : Int)
def emax (f : Format) : Int := f.bias
def width (f : Format) : Nat := f.precision + f.expBits
def infBits (f : Format) : Nat := (2 ^ f.expBits - 1) * 2 ^ (f.precision - 1)
end Format

/-- `⌊log₂ (num / den)⌋` for positive `num`, `den`. -/
def floorLog2 (num den : Nat) : Int :=
  let k : Int := (num.log2 : Int) - (den.log2 : Int)
  -- 2^k ≤ num/den < 2^(k+2); correct downwards if num/den < 2^k.
  let below : Bool :=
    if k ≥ 0 then num < den * 2 ^ k.toNat else num * 2 ^ (-k).toNat < den
  if below then k - 1 else k

/-- Divide and round to nearest, ties to even. -/
def divRoundEven (a b : Nat) : Nat :=
  let q := a / b
  let r := a % b
  if 2 * r > b then q + 1
  else if 2 * r < b then q
  else if q % 2 == 0 then q else q + 1

/-- The result of rounding: the bit pattern, and whether the value
overflowed to infinity or underflowed to zero. -/
structure Rounded where
  bits : Nat
  overflow : Bool := false
  underflow : Bool := false
  deriving Repr, BEq

/-- Round the positive rational `num / den` (or zero, when `num = 0`). -/
def roundRat (f : Format) (num den : Nat) : Rounded :=
  if num = 0 then { bits := 0 }
  else
    let p := f.precision
    let k := max (floorLog2 num den) f.emin
    -- Scale so that the significand has `p` bits: m ≈ num/den × 2^(p-1-k).
    let s : Int := (p : Int) - 1 - k
    let (a, b) := if s ≥ 0 then (num * 2 ^ s.toNat, den) else (num, den * 2 ^ (-s).toNat)
    let m := divRoundEven a b
    let (m, k) := if m ≥ 2 ^ p then (m / 2, k + 1) else (m, k)
    if k > f.emax then { bits := f.infBits, overflow := true }
    else if m = 0 then { bits := 0, underflow := true }
    else if m < 2 ^ (p - 1) then
      -- Subnormal: biased exponent 0.
      { bits := m }
    else
      let e := (k + f.bias).toNat
      { bits := e * 2 ^ (p - 1) + (m - 2 ^ (p - 1)) }

/-- Round `mantissa × radix^exponent`, where the radix is 2 for hexadecimal
literals and 10 for decimal ones. Exponents far outside the format's range
are decided without computing huge powers. -/
def roundLiteral (f : Format) (hex : Bool) (mantissa : Nat) (exponent : Int) : Rounded :=
  if mantissa = 0 then { bits := 0 }
  else if hex then
    let mag : Int := (mantissa.log2 : Int) + exponent
    if mag > f.emax + 2 then { bits := f.infBits, overflow := true }
    else if mag < f.emin - (f.precision : Int) - 2 then { bits := 0, underflow := true }
    else if exponent ≥ 0 then roundRat f (mantissa * 2 ^ exponent.toNat) 1
    else roundRat f mantissa (2 ^ (-exponent).toNat)
  else
    let digits : Int := (toString mantissa).length
    -- 10^(digits - 1 + exponent) ≤ value < 10^(digits + exponent).
    let mag := digits + exponent
    -- 2^(emax+1) < 10^((emax+1)·0.302 + 1); likewise for the low end.
    if mag - 1 > (f.emax + 1) * 31 / 100 + 1 then { bits := f.infBits, overflow := true }
    else if mag < (f.emin - (f.precision : Int)) * 31 / 100 - 2 then { bits := 0, underflow := true }
    else if exponent ≥ 0 then roundRat f (mantissa * 10 ^ exponent.toNat) 1
    else roundRat f mantissa (10 ^ (-exponent).toNat)

/-- A finite value decoded from a bit pattern: `(-1)^sign × m × 2^e`. -/
structure Decoded where
  negative : Bool
  m : Nat
  e : Int
  deriving Repr, BEq

/-- Decode a finite bit pattern; `none` for infinities and NaNs. -/
def decode (f : Format) (bits : Nat) : Option Decoded :=
  let fracBits := f.precision - 1
  let frac := bits % 2 ^ fracBits
  let be := (bits / 2 ^ fracBits) % 2 ^ f.expBits
  let neg := bits / 2 ^ (f.width - 1) % 2 == 1
  if be = 2 ^ f.expBits - 1 then none
  else if be = 0 then some ⟨neg, frac, f.emin - fracBits⟩
  else some ⟨neg, frac + 2 ^ fracBits, (be : Int) - f.bias - fracBits⟩

/-- Truncate a finite value toward zero (C11 6.3.1.4p1). -/
def Decoded.trunc (d : Decoded) : Int :=
  let mag : Nat := if d.e ≥ 0 then d.m * 2 ^ d.e.toNat else d.m / 2 ^ (-d.e).toNat
  if d.negative then -(mag : Int) else mag

/-- The bit pattern of `-x`. -/
def negate (f : Format) (bits : Nat) : Nat :=
  let sign := 2 ^ (f.width - 1)
  if bits ≥ sign then bits - sign else bits + sign

/-- Convert an integer exactly or with rounding to the format. -/
def ofInt (f : Format) (v : Int) : Nat :=
  let r := (roundRat f v.natAbs 1).bits
  if v < 0 then negate f r else r

/-! ## Exact arithmetic for constant folding

Arithmetic constant expressions are folded exactly on rationals and then
rounded once, which gives the correctly rounded IEEE result for finite
operands (round to nearest, ties to even). -/

/-- An exact finite value `num / den`, with `den > 0`. -/
structure Exact where
  num : Int
  den : Nat
  deriving Repr, BEq

def Decoded.toExact (d : Decoded) : Exact :=
  let mag : Int := d.m
  let v : Exact := if d.e ≥ 0 then ⟨mag * (2 ^ d.e.toNat : Nat), 1⟩ else ⟨mag, 2 ^ (-d.e).toNat⟩
  if d.negative then { v with num := -v.num } else v

/-- Round an exact value; a negative zero result keeps its sign when
`negZero` is set. -/
def ofExact (f : Format) (x : Exact) (negZero : Bool := false) : Rounded :=
  let r := roundRat f x.num.natAbs x.den
  if x.num < 0 || (x.num == 0 && negZero) then { r with bits := negate f r.bits } else r

def Exact.add (a b : Exact) : Exact := ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩
def Exact.sub (a b : Exact) : Exact := ⟨a.num * b.den - b.num * a.den, a.den * b.den⟩
def Exact.mul (a b : Exact) : Exact := ⟨a.num * b.num, a.den * b.den⟩
/-- Division by a nonzero value. -/
def Exact.div (a b : Exact) : Exact :=
  let n := a.num * b.den
  let d := (b.num * a.den)
  if d < 0 then ⟨-n, d.natAbs⟩ else ⟨n, d.toNat⟩
def Exact.lt (a b : Exact) : Bool := a.num * b.den < b.num * a.den
def Exact.isZero (a : Exact) : Bool := a.num == 0

/-- Whether a bit pattern has its sign bit set. -/
def isNegative (f : Format) (bits : Nat) : Bool := bits / 2 ^ (f.width - 1) % 2 == 1

/-- Whether a bit pattern is an infinity. -/
def isInf (f : Format) (bits : Nat) : Bool := bits % 2 ^ (f.width - 1) == f.infBits

end LeanCFrontend.Float
