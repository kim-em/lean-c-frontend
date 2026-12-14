/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import CFrontend.Float.CView

/-!
# Exact values of floating constants

Exact rational arithmetic on the values of finite floating bit patterns,
for the two places that compute with exact values rather than with IEEE
operations: GCC's folding of complex products and quotients in constant
expressions (`CFrontend/Elab/StaticInit.lean`), which rounds the exact
result, and printf's decimal conversions (`CFrontend/Interp/Printf.lean`),
which round the exact binary value to decimal digits. The rounding of an
exact value to a floating format is `lean-hardware-float`'s
(`IEEEFloat.LitConv.roundQBits`).
-/

namespace CFrontend.Float

open CFrontend.Ast (FloatBits)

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

/-- `x` rounded to `prec` significant bits, to nearest (ties to even),
with an unbounded exponent range. -/
def Exact.roundToPrecision (prec : Nat) (x : Exact) : Exact :=
  if x.num == 0 then x else
  let n := x.num.natAbs
  let e := floorLog2 n x.den
  -- |x| = m · 2^(e + 1 - prec) with `m` of `prec` bits, rounded.
  let sh : Int := (prec : Int) - 1 - e
  let m := if sh ≥ 0 then divRoundEven (n * 2 ^ sh.toNat) x.den
    else divRoundEven n (x.den * 2 ^ (-sh).toNat)
  let v : Exact := if sh ≥ 0 then ⟨m, 2 ^ sh.toNat⟩ else ⟨m * 2 ^ (-sh).toNat, 1⟩
  if x.num < 0 then v.neg else v

/-- The exact value of a finite bit pattern; `none` for infinities and
NaNs. -/
def exactOf (v : FloatBits) : Option Exact :=
  v.toSigExp?.map fun (s, m, e) =>
    let mag : Exact := if e ≥ 0 then ⟨(m * 2 ^ e.toNat : Nat), 1⟩ else ⟨m, 2 ^ (-e).toNat⟩
    if s then mag.neg else mag

/-- The precision (significand bits, the implicit one included) of the
format of `fk`. -/
def precisionOf (fk : FloatKind) : Nat :=
  match fk with
  | .float => 24
  | _ => 53

/-- An exact value rounded to the format of `fk`, to nearest, ties to even
(overflowing to an infinity); a zero result is `-0` when the value is
negative, or zero and `negZero` is set. -/
def ofExact (fk : FloatKind) (x : Exact) (negZero : Bool := false) : FloatBits :=
  let r := match fk with
    | .float => FloatBits.binary32
        (IEEEFloat.LitConv.roundQBits IEEEFloat.Format.binary32 .nearestEven false x.num.natAbs x.den 0).1
    | _ => FloatBits.binary64
        (IEEEFloat.LitConv.roundQBits IEEEFloat.Format.binary64 .nearestEven false x.num.natAbs x.den 0).1
  if x.num < 0 || (x.num == 0 && negZero) then r.neg else r

end CFrontend.Float

