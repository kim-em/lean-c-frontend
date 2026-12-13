/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import CFrontend.Float.Arith

/-!
# Complex multiplication and division

The product and quotient of two complex values as GCC's generated code
computes them at `-O0` (`docs/INTERP.md`, *Complex multiplication and
division*): `mul` for both formats, `divFloat` for `float _Complex` (through
binary64) and `divDouble` for `double _Complex`, whose `fused` flag selects
AArch64's fused multiply-adds instead of x86-64's separate products and
sums. A complex value is a pair `(re, im)` of bit patterns in the part
format. Addition, subtraction, negation and the mixed real/complex
operations are part by part and are left to the interpreter.
-/

namespace CFrontend.Float.Complex

/-- `+∞`. -/
private def posInf (f : Format) : Nat := f.infBits

/-- `+1`. -/
private def one (f : Format) : Nat := ofInt f 1

/-- C11 G.5.1's "box": `copysign(isinf(v) ? 1 : 0, v)`. -/
private def box (f : Format) (v : Nat) : Nat :=
  copysign f (if isInf f v then one f else 0) v

/-- `copysign(0, v)` when `v` is a NaN, else `v`. -/
private def zeroNaN (f : Format) (v : Nat) : Nat :=
  if isNaN f v then copysign f 0 v else v

/-- `(a + bi)(c + di)`: `x = ac - bd`, `y = ad + bc`, each product rounded,
then C11 G.5.1 Example 1's recovery of infinities when both parts are NaN. -/
def mul (f : Format) (a b c d : Nat) : Nat × Nat :=
  let ac := Float.mul f a c
  let bd := Float.mul f b d
  let ad := Float.mul f a d
  let bc := Float.mul f b c
  let x := sub f ac bd
  let y := add f ad bc
  if !(isNaN f x && isNaN f y) then (x, y)
  else
    -- `a` or `b` infinite.
    let r1 := isInf f a || isInf f b
    let (a, b, c, d) :=
      if r1 then (box f a, box f b, zeroNaN f c, zeroNaN f d) else (a, b, c, d)
    -- `c` or `d` infinite.
    let r2 := isInf f c || isInf f d
    let (a, b, c, d) :=
      if r2 then (zeroNaN f a, zeroNaN f b, box f c, box f d) else (a, b, c, d)
    -- An overflowed product.
    let r3 := !r1 && !r2 &&
      (isInf f ac || isInf f bd || isInf f ad || isInf f bc)
    let (a, b, c, d) :=
      if r3 then (zeroNaN f a, zeroNaN f b, zeroNaN f c, zeroNaN f d) else (a, b, c, d)
    if r1 || r2 || r3 then
      (Float.mul f (posInf f) (sub f (Float.mul f a c) (Float.mul f b d)),
       Float.mul f (posInf f) (add f (Float.mul f a d) (Float.mul f b c)))
    else (x, y)

/-- C11 G.5.1 Example 2's recovery, applied to the quotient `(x, y)` of
`(a + bi)/(c + di)` when both parts are NaN. The products here have a
factor `0` or `±1`, so they are exact and fusing them would not matter. -/
def divRecover (f : Format) (a b c d x y : Nat) : Nat × Nat :=
  if !(isNaN f x && isNaN f y) then (x, y)
  else if isZero f c && isZero f d && (!isNaN f a || !isNaN f b) then
    let i := copysign f (posInf f) c
    (Float.mul f i a, Float.mul f i b)
  else if (isInf f a || isInf f b) && isFinite f c && isFinite f d then
    let a := box f a
    let b := box f b
    (Float.mul f (posInf f) (add f (Float.mul f a c) (Float.mul f b d)),
     Float.mul f (posInf f) (sub f (Float.mul f b c) (Float.mul f a d)))
  else if (isInf f c || isInf f d) && isFinite f a && isFinite f b then
    let c := box f c
    let d := box f d
    (Float.mul f 0 (add f (Float.mul f a c) (Float.mul f b d)),
     Float.mul f 0 (sub f (Float.mul f b c) (Float.mul f a d)))
  else (x, y)

/-- A NaN as the hardware passes it through an operation (a quiet NaN with
its sign and payload): the recovery steps read the signs of NaN operands
(`copysign`), so the scaling below keeps them, as x86-64 and
AArch64 do, rather than producing `defaultNaN`. -/
private def quiet (f : Format) (v : Nat) : Nat :=
  let q := 2 ^ (f.precision - 2)
  if v / q % 2 == 1 then v else v + q

/-- `float _Complex` division (both targets): the parts widen to binary64,
`x = (ac + bd)/(c² + d²)`, `y = (bc - ad)/(c² + d²)`, each part rounds to
binary32, and then the recovery, in binary32 on the original parts (GCC 15:
`(FLT_MAX + FLT_MAX i)/(∞ + ∞ i)` has the real part `0·(FLT_MAX + FLT_MAX) =
0·∞`, a NaN, which in binary64 would be `0`). -/
def divFloat (a b c d : Nat) : Nat × Nat :=
  let f := binary64
  let w := convert binary32 binary64
  let (a0, b0, c0, d0) := (a, b, c, d)
  let (a, b, c, d) := (w a, w b, w c, w d)
  let den := add f (Float.mul f c c) (Float.mul f d d)
  let x := div f (add f (Float.mul f a c) (Float.mul f b d)) den
  let y := div f (sub f (Float.mul f b c) (Float.mul f a d)) den
  divRecover binary32 a0 b0 c0 d0 (convert binary64 binary32 x) (convert binary64 binary32 y)

/-- An exact binary64 constant `num / den`. -/
private def dbl (num : Int) (den : Nat) : Nat := (ofExact binary64 ⟨num, den⟩).bits

/-- `DBL_MAX / 2`. -/
private def big : Nat := binary64.infBits - 1 - 2 ^ 52
/-- `2^52`. -/
private def scaleUp : Nat := dbl (2 ^ 52) 1
/-- `2^-52`. -/
private def scaleDown : Nat := dbl 1 (2 ^ 52)
/-- `BIG / 2^52`. -/
private def bigDivS : Nat := Float.mul binary64 big scaleDown
/-- `1/2`. -/
private def half : Nat := dbl 1 2
/-- `DBL_MIN`. -/
private def dblMin : Nat := dbl 1 (2 ^ 1022)

/-- `x < y`, false when unordered. -/
private def lt (x y : Nat) : Bool := compare? binary64 x y == some .lt

/-- `x ≥ y`, false when unordered. -/
private def ge (x y : Nat) : Bool :=
  match compare? binary64 x y with
  | some .lt | none => false
  | _ => true

/-- `max(x, y)` as C's `fmax`: a NaN operand is ignored when the other is
a number. -/
private def fmax (x y : Nat) : Nat :=
  if isNaN binary64 x then y
  else if isNaN binary64 y then x
  else if lt x y then y else x

/-- `double _Complex` division: the scaling, Smith's algorithm with GCC's
alternative for `|r| < DBL_MIN`, and the recovery on the scaled values.
With `fused` (AArch64) each `p·q + s` is a fused multiply-add; otherwise
(x86-64) it is a product and then a sum. -/
def divDouble (fused : Bool) (a b c d : Nat) : Nat × Nat :=
  let f := binary64
  let ma (p q s : Nat) : Nat :=
    if fused then fma f p q s else add f (Float.mul f p q) s
  let ab := fmax (fabs f a) (fabs f b)
  let cd := fmax (fabs f c) (fabs f d)
  let sc (k : Nat) : Nat × Nat × Nat × Nat :=
    let m (v : Nat) : Nat := if isNaN f v then quiet f v else Float.mul f v k
    (m a, m b, m c, m d)
  let (a, b, c, d) :=
    if ge cd big then sc half
    else if lt cd scaleDown || (lt ab bigDivS && lt cd bigDivS) then sc scaleUp
    else (a, b, c, d)
  let (x, y) :=
    if lt (fabs f c) (fabs f d) then
      let r := div f c d
      let den := ma c r d
      if ge (fabs f r) dblMin then
        (div f (ma a r b) den, div f (ma b r (negate f a)) den)
      else
        (div f (ma c (div f a d) b) den, div f (ma c (div f b d) (negate f a)) den)
    else
      let r := div f d c
      let den := ma d r c
      if ge (fabs f r) dblMin then
        (div f (ma b r a) den, div f (ma (negate f a) r b) den)
      else
        (div f (ma d (div f b c) a) den, div f (ma (negate f d) (div f a c) b) den)
  divRecover f a b c d x y

end CFrontend.Float.Complex
