/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import CFrontend.Float.CView

/-!
# Complex multiplication and division

The product and quotient of two complex values as GCC's generated code
computes them at `-O0` (`docs/INTERP.md`, *Complex multiplication and
division*): `mul` for both formats, `divFloat` for `float _Complex` (through
binary64) and `divDouble` for `double _Complex`, which on AArch64 uses fused
multiply-adds instead of x86-64's separate products and sums. A complex value
is a pair `(re, im)` of bit patterns in the part format. Addition,
subtraction, negation and the mixed real/complex operations are part by part
and are left to the interpreter. Every operation is the target's C view
(`a64`, true for AArch64; `CFrontend/Float/CView.lean`): the recovery reads
the signs of NaNs, which differ between the targets.
-/

namespace CFrontend.Float.Complex

open CFrontend.Ast (FloatBits)
open CFrontend.Ast.FloatBits

/-- `+∞` in the format of `v`. -/
private def posInf (v : FloatBits) : FloatBits := inf v.format false

/-- `+1` in the format of `v`. -/
private def one (v : FloatBits) : FloatBits := ofInt v.format 1

/-- `+0` in the format of `v`. -/
private def zeroOf (v : FloatBits) : FloatBits := zero v.format

/-- C11 G.5.1's "box": `copysign(isinf(v) ? 1 : 0, v)`. -/
private def box (v : FloatBits) : FloatBits :=
  copysign (if v.isInf then one v else zeroOf v) v

/-- `copysign(0, v)` when `v` is a NaN, else `v`. -/
private def zeroNaN (v : FloatBits) : FloatBits :=
  if v.isNaN then copysign (zeroOf v) v else v

/-- `(a + bi)(c + di)`: `x = ac - bd`, `y = ad + bc`, each product rounded,
then C11 G.5.1 Example 1's recovery of infinities when both parts are NaN. -/
def mul (a64 : Bool) (a b c d : FloatBits) : FloatBits × FloatBits :=
  let m := FloatBits.mul a64
  let ac := m a c
  let bd := m b d
  let ad := m a d
  let bc := m b c
  let x := sub a64 ac bd
  let y := add a64 ad bc
  if !(x.isNaN && y.isNaN) then (x, y)
  else
    -- `a` or `b` infinite.
    let r1 := a.isInf || b.isInf
    let (a, b, c, d) :=
      if r1 then (box a, box b, zeroNaN c, zeroNaN d) else (a, b, c, d)
    -- `c` or `d` infinite.
    let r2 := c.isInf || d.isInf
    let (a, b, c, d) :=
      if r2 then (zeroNaN a, zeroNaN b, box c, box d) else (a, b, c, d)
    -- An overflowed product.
    let r3 := !r1 && !r2 && (ac.isInf || bd.isInf || ad.isInf || bc.isInf)
    let (a, b, c, d) :=
      if r3 then (zeroNaN a, zeroNaN b, zeroNaN c, zeroNaN d) else (a, b, c, d)
    if r1 || r2 || r3 then
      (m (posInf x) (sub a64 (m a c) (m b d)), m (posInf x) (add a64 (m a d) (m b c)))
    else (x, y)

/-- C11 G.5.1 Example 2's recovery, applied to the quotient `(x, y)` of
`(a + bi)/(c + di)` when both parts are NaN. The products here have a
factor `0` or `±1`, so they are exact and fusing them would not matter. -/
def divRecover (a64 : Bool) (a b c d x y : FloatBits) : FloatBits × FloatBits :=
  let m := FloatBits.mul a64
  if !(x.isNaN && y.isNaN) then (x, y)
  else if c.isZero && d.isZero && (!a.isNaN || !b.isNaN) then
    let i := copysign (posInf c) c
    (m i a, m i b)
  else if (a.isInf || b.isInf) && c.isFinite && d.isFinite then
    let a := box a
    let b := box b
    (m (posInf x) (add a64 (m a c) (m b d)), m (posInf x) (sub a64 (m b c) (m a d)))
  else if (c.isInf || d.isInf) && a.isFinite && b.isFinite then
    let c := box c
    let d := box d
    (m (zeroOf x) (add a64 (m a c) (m b d)), m (zeroOf x) (sub a64 (m b c) (m a d)))
  else (x, y)

/-- `float _Complex` division (both targets): the parts widen to binary64,
`x = (ac + bd)/(c² + d²)`, `y = (bc - ad)/(c² + d²)`, each part rounds to
binary32, and then the recovery, in binary32 on the original parts (GCC 15:
`(FLT_MAX + FLT_MAX i)/(∞ + ∞ i)` has the real part `0·(FLT_MAX + FLT_MAX) =
0·∞`, a NaN, which in binary64 would be `0`). -/
def divFloat (a64 : Bool) (a b c d : FloatBits) : FloatBits × FloatBits :=
  let m := FloatBits.mul a64
  let w := convert a64 .binary64
  let (a0, b0, c0, d0) := (a, b, c, d)
  let (a, b, c, d) := (w a, w b, w c, w d)
  let den := add a64 (m c c) (m d d)
  let x := FloatBits.div a64 (add a64 (m a c) (m b d)) den
  let y := FloatBits.div a64 (sub a64 (m b c) (m a d)) den
  divRecover a64 a0 b0 c0 d0 (convert a64 .binary32 x) (convert a64 .binary32 y)

/-- A binary64 bit pattern. -/
private def dbl (n : Nat) : FloatBits := .binary64 (BitVec.ofNat 64 n)

/-- `DBL_MAX / 2`. -/
private def big : FloatBits := dbl 0x7fdfffffffffffff
/-- `2^52`. -/
private def scaleUp : FloatBits := dbl 0x4330000000000000
/-- `2^-52`. -/
private def scaleDown : FloatBits := dbl 0x3cb0000000000000
/-- `BIG / 2^52`. -/
private def bigDivS : FloatBits := dbl 0x7c9fffffffffffff
/-- `1/2`. -/
private def half : FloatBits := dbl 0x3fe0000000000000
/-- `DBL_MIN`. -/
private def dblMin : FloatBits := dbl 0x0010000000000000

/-- `x < y`, false when unordered. -/
private def lt (x y : FloatBits) : Bool := compare? x y == some .lt

/-- `x ≥ y`, false when unordered. -/
private def ge (x y : FloatBits) : Bool :=
  match compare? x y with
  | some .lt | none => false
  | _ => true

/-- `max(x, y)` as C's `fmax`: a NaN operand is ignored when the other is
a number. -/
private def fmax (x y : FloatBits) : FloatBits :=
  if x.isNaN then y
  else if y.isNaN then x
  else if lt x y then y else x

/-- `double _Complex` division: the scaling, Smith's algorithm with GCC's
alternative for `|r| < DBL_MIN`, and the recovery on the scaled values.
On AArch64 each `p·q + s` is a fused multiply-add; on x86-64 it is a product
and then a sum. -/
def divDouble (a64 : Bool) (a b c d : FloatBits) : FloatBits × FloatBits :=
  let m := FloatBits.mul a64
  let dv := FloatBits.div a64
  let ma (p q s : FloatBits) : FloatBits :=
    if a64 then fma a64 p q s else add a64 (m p q) s
  let ab := fmax a.fabs b.fabs
  let cd := fmax c.fabs d.fabs
  let sc (k : FloatBits) : FloatBits × FloatBits × FloatBits × FloatBits :=
    let s (v : FloatBits) : FloatBits := if v.isNaN then v.quiet else m v k
    (s a, s b, s c, s d)
  let (a, b, c, d) :=
    if ge cd big then sc half
    else if lt cd scaleDown || (lt ab bigDivS && lt cd bigDivS) then sc scaleUp
    else (a, b, c, d)
  let (x, y) :=
    if lt c.fabs d.fabs then
      let r := dv c d
      let den := ma c r d
      if ge r.fabs dblMin then
        (dv (ma a r b) den, dv (ma b r a.neg) den)
      else
        (dv (ma c (dv a d) b) den, dv (ma c (dv b d) a.neg) den)
    else
      let r := dv d c
      let den := ma d r c
      if ge r.fabs dblMin then
        (dv (ma b r a) den, dv (ma a.neg r b) den)
      else
        (dv (ma d (dv b c) a) den, dv (ma d.neg (dv a c) b) den)
  divRecover a64 a b c d x y

end CFrontend.Float.Complex
