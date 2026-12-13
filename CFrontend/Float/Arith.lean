/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import CFrontend.Float.Literal

/-!
# Floating-point arithmetic (temporary)

PLAN.md: every floating-point computation uses `lean-hardware-float`'s C view.
Until it is available, this module is the temporary stand-in, with a small
interface (`add`, `sub`, `mul`, `div`, `fma`, `sqrt`, `fabs`, `copysign`,
`isFinite`, `compare?`, `convert`, `toIntTrunc?`, `formatPrintf`; `isNaN`,
`isZero`, `isInf`, `isNegative`, `negate` in `CFrontend.Float.Literal`) to be
swapped for it.

Values are IEEE 754 binary32 or binary64 bit patterns, as `Nat`s below
`2 ^ f.width`. Every operation rounds to nearest, ties to even, computing
the exact result on rationals and rounding once.

**NaNs.** An operation with a NaN operand returns it quietened, keeping
its sign and payload, the first one when both operands are NaNs (as x86-64
SSE and AArch64 do, without AArch64's default-NaN mode); a conversion
between the formats keeps the sign and the leading payload bits. An invalid
operation (`∞ - ∞`, `0 × ∞`, ...) returns the target's default NaN
(`defaultNaN`, quiet with an empty payload): its sign is set on x86-64 and
clear on AArch64 (the `negNaN` argument, `true` by default). The signs of
NaNs are observable through `copysign`, which complex division's recovery
reads (`CFrontend.Float.Complex`).
-/

namespace CFrontend.Float

/-- The width of the trailing significand field. -/
private def fracBits (f : Format) : Nat := f.precision - 1

/-- Whether a bit pattern is a NaN. -/
def isNaN (f : Format) (x : Nat) : Bool :=
  let be := (x / 2 ^ fracBits f) % 2 ^ f.expBits
  be == 2 ^ f.expBits - 1 && x % 2 ^ fracBits f != 0

/-- Whether a bit pattern is `+0` or `-0`. -/
def isZero (f : Format) (x : Nat) : Bool := x % 2 ^ (f.width - 1) == 0

/-- The default NaN: quiet bit set, zero payload, and the sign set (x86-64)
or clear (AArch64, `negNaN := false`). -/
def defaultNaN (f : Format) (negNaN : Bool := true) : Nat :=
  (if negNaN then 2 ^ (f.width - 1) else 0) + f.infBits + 2 ^ (fracBits f - 1)

/-- A NaN quietened: its quiet bit set, its sign and payload kept. -/
def quietNaN (f : Format) (x : Nat) : Nat :=
  let q := 2 ^ (fracBits f - 1)
  if x / q % 2 == 1 then x else x + q

/-- The NaN an operation with a NaN operand returns: the first NaN operand,
quietened. -/
private def nanOf (f : Format) (x y : Nat) : Nat :=
  if isNaN f x then quietNaN f x else quietNaN f y

/-- `±∞`. -/
private def inf (f : Format) (neg : Bool) : Nat :=
  if neg then negate f f.infBits else f.infBits

/-- `±0`. -/
private def zero (f : Format) (neg : Bool) : Nat :=
  if neg then 2 ^ (f.width - 1) else 0

/-- The exact value of a finite pattern. -/
private def exactOf (f : Format) (x : Nat) : Exact :=
  match decode f x with
  | some d => d.toExact
  | none => ⟨0, 1⟩

/-- Round an exact result; `negZero` gives the sign of an exact zero. -/
private def roundExact (f : Format) (v : Exact) (negZero : Bool) : Nat :=
  (ofExact f v negZero).bits

def add (f : Format) (x y : Nat) (negNaN : Bool := true) : Nat :=
  let sx := isNegative f x
  let sy := isNegative f y
  if isNaN f x || isNaN f y then nanOf f x y
  else if isInf f x && isInf f y then (if sx == sy then x else defaultNaN f negNaN)
  else if isInf f x then x
  else if isInf f y then y
  else
    -- An exact zero sum is `-0` only when both operands are `-0`
    -- (IEEE 754 §6.3, rounding to nearest).
    roundExact f ((exactOf f x).add (exactOf f y)) (sx && sy)

def sub (f : Format) (x y : Nat) (negNaN : Bool := true) : Nat :=
  add f x (if isNaN f y then y else negate f y) negNaN

def mul (f : Format) (x y : Nat) (negNaN : Bool := true) : Nat :=
  let s := isNegative f x != isNegative f y
  if isNaN f x || isNaN f y then nanOf f x y
  else if isInf f x || isInf f y then
    if isZero f x || isZero f y then defaultNaN f negNaN else inf f s
  else roundExact f ((exactOf f x).mul (exactOf f y)) s

def div (f : Format) (x y : Nat) (negNaN : Bool := true) : Nat :=
  let s := isNegative f x != isNegative f y
  if isNaN f x || isNaN f y then nanOf f x y
  else if isInf f x then (if isInf f y then defaultNaN f negNaN else inf f s)
  else if isInf f y then zero f s
  else if isZero f y then (if isZero f x then defaultNaN f negNaN else inf f s)
  else roundExact f ((exactOf f x).div (exactOf f y)) s

/-- `x × y + z` rounded once (IEEE 754 fusedMultiplyAdd). `∞ × 0` is an
invalid operation whatever `z` is; an exact zero result is `-0` only when the
exact product and `z` are both negative zeros (rounding to nearest). -/
def fma (f : Format) (x y z : Nat) (negNaN : Bool := true) : Nat :=
  let s := isNegative f x != isNegative f y
  if isNaN f x || isNaN f y then nanOf f x y
  else if isNaN f z then quietNaN f z
  else if (isInf f x && isZero f y) || (isZero f x && isInf f y) then defaultNaN f negNaN
  else if isInf f x || isInf f y then
    if isInf f z && isNegative f z != s then defaultNaN f negNaN else inf f s
  else if isInf f z then z
  else
    roundExact f (((exactOf f x).mul (exactOf f y)).add (exactOf f z))
      (s && isNegative f z)

/-- `⌊√n⌋`, by Newton's iteration from above. -/
partial def isqrt (n : Nat) : Nat :=
  if n < 2 then n
  else
    let rec go (x : Nat) : Nat :=
      let y := (x + n / x) / 2
      if y ≥ x then x else go y
    go (2 ^ (n.log2 / 2 + 1))

def sqrt (f : Format) (x : Nat) (negNaN : Bool := true) : Nat :=
  if isNaN f x then quietNaN f x
  else if isZero f x then x
  else if isNegative f x then defaultNaN f negNaN
  else if isInf f x then x
  else
    match decode f x with
    | none => defaultNaN f negNaN
    | some d =>
      -- x = m × 2^e with e even; scale m by 4^k so that the root has at
      -- least p + 3 bits. Then √x = (r + δ) × 2^(e/2 − k) with 0 ≤ δ < 1,
      -- and r + ½ (when δ > 0) rounds the same way as r + δ, since every
      -- rounding boundary is an integer multiple of 2 in units of r.
      let (m, e) := if d.e % 2 == 0 then (d.m, d.e) else (d.m * 2, d.e - 1)
      let k := f.precision + 3
      let n := m * 4 ^ k
      let r := isqrt n
      let num := 2 * r + (if r * r == n then 0 else 1)
      let sh : Int := e / 2 - k - 1
      let v : Exact := if sh ≥ 0 then ⟨num * (2 ^ sh.toNat : Nat), 1⟩ else ⟨num, 2 ^ (-sh).toNat⟩
      roundExact f v false

def fabs (f : Format) (x : Nat) : Nat := x % 2 ^ (f.width - 1)

/-- `x` with the sign of `y` (C11 7.12.11.1), NaNs included. -/
def copysign (f : Format) (x y : Nat) : Nat :=
  if isNegative f y then fabs f x + 2 ^ (f.width - 1) else fabs f x

/-- Whether a bit pattern is finite (neither an infinity nor a NaN). -/
def isFinite (f : Format) (x : Nat) : Bool := !(isInf f x || isNaN f x)

/-- IEEE comparison: `none` when unordered (either operand is a NaN);
`-0` and `+0` are equal. -/
def compare? (f : Format) (x y : Nat) : Option Ordering :=
  if isNaN f x || isNaN f y then none
  else
    -- Order key: infinities as ±2 classes around the finite values.
    let cls (z : Nat) : Int :=
      if isInf f z then (if isNegative f z then -1 else 1) else 0
    let cx := cls x
    let cy := cls y
    if cx != cy then some (if cx < cy then .lt else .gt)
    else if cx != 0 then some .eq
    else
      let a := exactOf f x
      let b := exactOf f y
      some (if a.lt b then .lt else if b.lt a then .gt else .eq)

/-- Convert between formats: exact when widening, rounded to nearest (ties
to even) when narrowing. A NaN keeps its sign and the leading bits of its
payload, quietened, as the hardware does on both targets (the sign is observable:
complex division reads it with `copysign`). -/
def convert (src dst : Format) (x : Nat) : Nat :=
  if isNaN src x then
    let payload := x % 2 ^ fracBits src
    let p := if dst.precision ≥ src.precision then payload * 2 ^ (dst.precision - src.precision)
      else payload / 2 ^ (src.precision - dst.precision)
    (if isNegative src x then 2 ^ (dst.width - 1) else 0) + dst.infBits + (p ||| 2 ^ (fracBits dst - 1))
  else if isInf src x then inf dst (isNegative src x)
  else roundExact dst (exactOf src x) (isNegative src x)

/-- Truncate toward zero (C11 6.3.1.4p1); `none` for infinities and NaNs. -/
def toIntTrunc? (f : Format) (x : Nat) : Option Int :=
  (decode f x).map Decoded.trunc

/-! ## printf conversions -/

private def pow10 (n : Nat) : Nat := 10 ^ n

/-- `round(num/den × 10^s)`, ties to even. -/
private def roundScaled (num den : Nat) (s : Int) : Nat :=
  if s ≥ 0 then divRoundEven (num * pow10 s.toNat) den
  else divRoundEven num (den * pow10 (-s).toNat)

/-- Whether `num/den ≥ 10^E`. -/
private def gePow10 (num den : Nat) (E : Int) : Bool :=
  if E ≥ 0 then num ≥ den * pow10 E.toNat else num * pow10 (-E).toNat ≥ den

/-- `⌊log₁₀ (num/den)⌋` for a positive value. -/
private partial def floorLog10 (num den : Nat) : Int :=
  let est : Int := ((num.log2 : Int) - (den.log2 : Int)) * 30103 / 100000
  let rec down (E : Int) : Int := if gePow10 num den E then E else down (E - 1)
  let rec up (E : Int) : Int := if gePow10 num den (E + 1) then up (E + 1) else E
  up (down (est + 1))

private def zeros (n : Nat) : String := "".pushn '0' n
private def takeS (s : String) (n : Nat) : String := String.ofList (s.toList.take n)
private def dropS (s : String) (n : Nat) : String := String.ofList (s.toList.drop n)

/-- `%f` of `num/den`. -/
private def fixedStr (num den prec : Nat) (alt : Bool) : String :=
  let n := roundScaled num den prec
  let s := toString n
  let s := zeros (prec + 1 - s.length) ++ s
  let ip := takeS s (s.length - prec)
  let fp := dropS s (s.length - prec)
  if prec == 0 then (if alt then ip ++ "." else ip) else ip ++ "." ++ fp

/-- The digits and decimal exponent of `num/den` rounded to `prec + 1`
significant digits (`num > 0`). -/
private def sciDigits (num den prec : Nat) : String × Int :=
  let E := floorLog10 num den
  let n := roundScaled num den ((prec : Int) - E)
  if n ≥ pow10 (prec + 1) then
    (toString (roundScaled num den ((prec : Int) - (E + 1))), E + 1)
  else (toString n, E)

/-- `%e` of `num/den`. -/
private def expStr (num den prec : Nat) (alt : Bool) : String :=
  let (ds, E) := if num == 0 then (zeros (prec + 1), (0 : Int)) else sciDigits num den prec
  let mant := if prec == 0 then (if alt then takeS ds 1 ++ "." else takeS ds 1)
    else takeS ds 1 ++ "." ++ dropS ds 1
  let es := toString E.natAbs
  mant ++ "e" ++ (if E < 0 then "-" else "+") ++ zeros (2 - es.length) ++ es

/-- Remove trailing zeros after a decimal point, and then the point. -/
private def stripZeros (s : String) : String :=
  if !s.contains '.' then s
  else
    let cs := s.toList.reverse.dropWhile (· == '0')
    let cs := match cs with
      | '.' :: rest => rest
      | cs => cs
    String.ofList cs.reverse

/-- `%g` of `num/den`. -/
private def generalStr (num den prec : Nat) (alt : Bool) : String :=
  let P := if prec == 0 then 1 else prec
  let X : Int := if num == 0 then 0 else (sciDigits num den (P - 1)).2
  if X < P && X ≥ -4 then
    let s := fixedStr num den (P - 1 - X).toNat alt
    if alt then s else stripZeros s
  else
    let s := expStr num den (P - 1) alt
    if alt then s
    else
      match s.splitOn "e" with
      | [m, e] => stripZeros m ++ "e" ++ e
      | _ => s

/-- The text printf writes for the magnitude of `x` under the conversion
`conv` (`f`, `F`, `e`, `E`, `g` or `G`), as glibc prints it: the exact
binary value rounded to the requested digits, ties to even. The sign is not
included (see `isNegative`); `prec` defaults to 6; `alt` is the `#` flag. -/
def formatPrintf (f : Format) (x : Nat) (conv : Char) (prec : Option Nat) (alt : Bool) : String :=
  let upper := conv.isUpper
  let up (s : String) : String := if upper then s.toUpper else s
  if isNaN f x then up "nan"
  else if isInf f x then up "inf"
  else
    let v := exactOf f x
    let num := v.num.natAbs
    let den := v.den
    let p := prec.getD 6
    match conv.toLower with
    | 'f' => fixedStr num den p alt
    | 'e' => up (expStr num den p alt)
    | _ => up (generalStr num den p alt)

end CFrontend.Float
