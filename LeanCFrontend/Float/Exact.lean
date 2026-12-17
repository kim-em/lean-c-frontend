/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Float.CView

/-!
# Exact values of floating constants

Exact rational arithmetic on the values of finite floating bit patterns,
for the two places that compute with exact values rather than with IEEE
operations: GCC's folding of complex products and quotients in constant
expressions (`LeanCFrontend/Elab/StaticInit.lean`), which rounds the exact
result, and printf's decimal conversions (`LeanCFrontend/Interp/Printf.lean`),
which round the exact binary value to decimal digits. Every rounding of
an exact value to binary is `lean-hardware-float`'s: to a precision with no
exponent limit (`roundToPrecision`, `IEEEFloat.LitConv.roundQ` in a wide
format), and to a floating format (`ofExact`, `IEEEFloat.LitConv.roundQBits`).
-/

namespace LeanCFrontend.Float

open LeanCFrontend.Ast (FloatBits)

/-- An exact rational `num / den`, with `den > 0`. -/
structure Exact where
  num : Int
  den : Nat
  deriving Repr, BEq

namespace Exact

def add (a b : Exact) : Exact := ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩
def sub (a b : Exact) : Exact := ⟨a.num * b.den - b.num * a.den, a.den * b.den⟩
def mul (a b : Exact) : Exact := ⟨a.num * b.num, a.den * b.den⟩
/-- Division by a nonzero value. -/
def div (a b : Exact) : Exact :=
  let n := a.num * b.den
  let d := (b.num * a.den)
  if d < 0 then ⟨-n, d.natAbs⟩ else ⟨n, d.toNat⟩
def lt (a b : Exact) : Bool := a.num * b.den < b.num * a.den
def isZero (a : Exact) : Bool := a.num == 0
def neg (a : Exact) : Exact := { a with num := -a.num }

end Exact

/-- Divide and round to nearest, ties to even. -/
def divRoundEven (a b : Nat) : Nat :=
  let q := a / b
  let r := a % b
  if 2 * r > b then q + 1
  else if 2 * r < b then q
  else if q % 2 == 0 then q else q + 1

/-- The exact value of a finite bit pattern; `none` for infinities and
NaNs. -/
def exactOf (v : FloatBits) : Option Exact :=
  v.toSigExp?.map fun (s, m, e) =>
    let mag : Exact := if e ≥ 0 then ⟨(m * 2 ^ e.toNat : Nat), 1⟩ else ⟨m, 2 ^ (-e).toNat⟩
    if s then mag.neg else mag

/-- The precision (significand bits, the implicit one included) of the
format `fk`. -/
def precisionOf (fk : FloatFormat) : Nat :=
  match fk with
  | .binary32 => 24
  | .binary64 => 53
  | .x87Extended => 64
  | .binary128 => 113

/-- A format with the precision of `fk`'s and a 32-bit exponent field:
its normal values run from about `2^-(2^31)` to `2^(2^31)`, so every exact
value the folding of a complex product or quotient produces (of finite
parts, between `2^-1074` and `2^1024`, so within about `2^±4300`) is in its
normal range, where rounding to it is rounding to the precision alone. The
library's rounding never forms `2^bias`, so the wide field costs nothing. -/
def widePrecisionFormat (fk : FloatFormat) : IEEEFloat.Format := ⟨32, precisionOf fk⟩

/-- `x` rounded to the precision of `fk` (24 or 53 significant bits), to
nearest with ties to even, with no exponent limit for the values it is
used on (`widePrecisionFormat`): `lean-hardware-float`'s rounding
(`IEEEFloat.LitConv.roundQ`) in the wide format. -/
def roundToPrecision (fk : FloatFormat) (x : Exact) : Exact :=
  if x.num == 0 then x else
  let f := widePrecisionFormat fk
  let (v, _) := IEEEFloat.LitConv.roundQ f .nearestEven (x.num < 0) x.num.natAbs x.den 0
  match v with
  | .finite s .. =>
    let e := v.qexp
    let mag : Exact := if e ≥ 0 then ⟨(v.sig * 2 ^ e.toNat : Nat), 1⟩ else ⟨v.sig, 2 ^ (-e).toNat⟩
    if s then mag.neg else mag
  -- Not reached: the wide format does not overflow on these values.
  | _ => x

/-- An exact value rounded to the format of `fk`, to nearest, ties to even
(overflowing to an infinity); a zero result is `-0` when the value is
negative, or zero and `negZero` is set. -/
def ofExact (fk : FloatFormat) (x : Exact) (negZero : Bool := false) : FloatBits :=
  let r := match fk with
    | .binary32 => FloatBits.binary32
        (IEEEFloat.LitConv.roundQBits IEEEFloat.Format.binary32 .nearestEven false x.num.natAbs x.den 0).1
    | .binary64 => FloatBits.binary64
        (IEEEFloat.LitConv.roundQBits IEEEFloat.Format.binary64 .nearestEven false x.num.natAbs x.den 0).1
    | .binary128 => FloatBits.binary128
        (IEEEFloat.LitConv.roundQBits IEEEFloat.Format.binary128 .nearestEven false x.num.natAbs x.den 0).1
    | .x87Extended => FloatBits.x87Extended (x87.ofRatio x.num.natAbs x.den)
  if x.num < 0 || (x.num == 0 && negZero) then r.neg else r

end LeanCFrontend.Float

