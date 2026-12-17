/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Float.Exact

/-!
# printf's floating conversions

The text `printf` writes for `%f`, `%e` and `%g` (C11 7.21.6.1p8), as glibc
prints it: the exact binary value rounded to the requested number of
decimal digits, ties to even.
-/

namespace LeanCFrontend.Interp

open LeanCFrontend.Ast (FloatBits)
open LeanCFrontend.Float (Exact exactOf divRoundEven)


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
def formatPrintf (x : FloatBits) (conv : Char) (prec : Option Nat) (alt : Bool) : String :=
  let upper := conv.isUpper
  let up (s : String) : String := if upper then s.toUpper else s
  if x.isNaN then up "nan"
  else if x.isInf then up "inf"
  else
    let v := (exactOf x).getD ⟨0, 1⟩
    let num := v.num.natAbs
    let den := v.den
    let p := prec.getD 6
    match conv.toLower with
    | 'f' => fixedStr num den p alt
    | 'e' => up (expStr num den p alt)
    | _ => up (generalStr num den p alt)

end LeanCFrontend.Interp
