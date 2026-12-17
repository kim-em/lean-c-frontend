/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Float.CView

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
(`a64`, true for AArch64; `LeanCFrontend/Float/CView.lean`): the recovery reads
the signs of NaNs, which differ between the targets.

The algorithms are written over their arithmetic operations (`Ops`), each
giving the exceptions it raises, which are accumulated: the C view's
(`Ops.default`, raising none), or those of a rounding mode
(`LeanCFrontend.Interp`, in the scope of `#pragma STDC FENV_ACCESS ON`). The
comparisons and sign operations of the algorithms raise nothing when the
operands are numbers.
-/

namespace LeanCFrontend.Float.Complex

open LeanCFrontend.Ast (FloatBits)
open LeanCFrontend.Ast.FloatBits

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

/-- The arithmetic operations of the algorithms, each with the exceptions
(a bit mask) it raises. -/
structure Ops where
  add : FloatBits → FloatBits → FloatBits × Nat
  sub : FloatBits → FloatBits → FloatBits × Nat
  mul : FloatBits → FloatBits → FloatBits × Nat
  div : FloatBits → FloatBits → FloatBits × Nat
  fma : FloatBits → FloatBits → FloatBits → FloatBits × Nat
  convert : FloatFormat → FloatBits → FloatBits × Nat

/-- The C view's operations (in the default environment), raising none. -/
def Ops.default (a64 : Bool) : Ops where
  add x y := (FloatBits.add a64 x y, 0)
  sub x y := (FloatBits.sub a64 x y, 0)
  mul x y := (FloatBits.mul a64 x y, 0)
  div x y := (FloatBits.div a64 x y, 0)
  fma x y z := (FloatBits.fma a64 x y z, 0)
  convert f x := (FloatBits.convert a64 f x, 0)

/-- A computation accumulating exceptions. -/
abbrev CM := StateM Nat

private def raise (p : FloatBits × Nat) : CM FloatBits := do
  modify (· ||| p.2)
  return p.1

/-- `(a + bi)(c + di)`: `x = ac - bd`, `y = ad + bc`, each product rounded,
then C11 G.5.1 Example 1's recovery of infinities when both parts are NaN. -/
def mulM (o : Ops) (a b c d : FloatBits) : CM (FloatBits × FloatBits) := do
  let m (x y : FloatBits) := raise (o.mul x y)
  let ac ← m a c
  let bd ← m b d
  let ad ← m a d
  let bc ← m b c
  let x ← raise (o.sub ac bd)
  let y ← raise (o.add ad bc)
  if !(x.isNaN && y.isNaN) then return (x, y)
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
    let ac ← m a c
    let bd ← m b d
    let re ← m (posInf x) (← raise (o.sub ac bd))
    let ad ← m a d
    let bc ← m b c
    let im ← m (posInf x) (← raise (o.add ad bc))
    return (re, im)
  else return (x, y)

def mul (a64 : Bool) (a b c d : FloatBits) : FloatBits × FloatBits :=
  (mulM (Ops.default a64) a b c d).run' 0

/-- C11 G.5.1 Example 2's recovery, applied to the quotient `(x, y)` of
`(a + bi)/(c + di)` when both parts are NaN. The products here have a
factor `0` or `±1`, so they are exact and fusing them would not matter. -/
def divRecoverM (o : Ops) (a b c d x y : FloatBits) : CM (FloatBits × FloatBits) := do
  let m (x y : FloatBits) := raise (o.mul x y)
  if !(x.isNaN && y.isNaN) then return (x, y)
  else if c.isZero && d.isZero && (!a.isNaN || !b.isNaN) then
    let i := copysign (posInf c) c
    return (← m i a, ← m i b)
  else if (a.isInf || b.isInf) && c.isFinite && d.isFinite then
    let a := box a
    let b := box b
    let re ← m (posInf x) (← raise (o.add (← m a c) (← m b d)))
    let im ← m (posInf x) (← raise (o.sub (← m b c) (← m a d)))
    return (re, im)
  else if (c.isInf || d.isInf) && a.isFinite && b.isFinite then
    let c := box c
    let d := box d
    let re ← m (zeroOf x) (← raise (o.add (← m a c) (← m b d)))
    let im ← m (zeroOf x) (← raise (o.sub (← m b c) (← m a d)))
    return (re, im)
  else return (x, y)

def divRecover (a64 : Bool) (a b c d x y : FloatBits) : FloatBits × FloatBits :=
  (divRecoverM (Ops.default a64) a b c d x y).run' 0

/-- `float _Complex` division (both targets): the parts widen to binary64,
`x = (ac + bd)/(c² + d²)`, `y = (bc - ad)/(c² + d²)`, each part rounds to
binary32, and then the recovery, in binary32 on the original parts (GCC 15:
`(FLT_MAX + FLT_MAX i)/(∞ + ∞ i)` has the real part `0·(FLT_MAX + FLT_MAX) =
0·∞`, a NaN, which in binary64 would be `0`). -/
def divFloatM (o : Ops) (a b c d : FloatBits) : CM (FloatBits × FloatBits) := do
  let m (x y : FloatBits) := raise (o.mul x y)
  let w (x : FloatBits) := raise (o.convert .binary64 x)
  let (a0, b0, c0, d0) := (a, b, c, d)
  let a ← w a
  let b ← w b
  let c ← w c
  let d ← w d
  let den ← raise (o.add (← m c c) (← m d d))
  let x ← raise (o.div (← raise (o.add (← m a c) (← m b d))) den)
  let y ← raise (o.div (← raise (o.sub (← m b c) (← m a d))) den)
  divRecoverM o a0 b0 c0 d0 (← raise (o.convert .binary32 x)) (← raise (o.convert .binary32 y))

def divFloat (a64 : Bool) (a b c d : FloatBits) : FloatBits × FloatBits :=
  (divFloatM (Ops.default a64) a b c d).run' 0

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

/-- `x > y`, false when unordered. -/
private def gt (x y : FloatBits) : Bool := compare? x y == some .gt

/-- `double _Complex` division: the scaling, Smith's algorithm with GCC's
alternative for `|r| ≤ DBL_MIN` (or a NaN `r`), and the recovery on the
scaled values. The scaling tests the divisor's larger part as Smith's
branch picks it (`|d|` if `|c| < |d|`, else `|c|`, so a NaN `c`), and
scales up outside the `< 2^-52` case only when one dividend part is below
`DBL_MIN` and the other below `BIG/2^52` (issue #145).
On AArch64 each `p·q + s` (and `s - p·q`) is a fused multiply-add; on x86-64
it is a product and then a sum (a difference). -/
def divDoubleM (a64 : Bool) (o : Ops) (a b c d : FloatBits) : CM (FloatBits × FloatBits) := do
  let m (x y : FloatBits) := raise (o.mul x y)
  let dv (x y : FloatBits) := raise (o.div x y)
  let ma (p q s : FloatBits) : CM FloatBits := do
    if a64 then raise (o.fma p q s) else raise (o.add (← m p q) s)
  -- `s - p·q` (which rounds `p·q`, not `(-p)·q`, in a directed mode).
  let ms (p q s : FloatBits) : CM FloatBits := do
    if a64 then raise (o.fma p.neg q s) else raise (o.sub s (← m p q))
  let cd := if lt c.fabs d.fabs then d.fabs else c.fabs
  let sc (k : FloatBits) : CM (FloatBits × FloatBits × FloatBits × FloatBits) := do
    let s (v : FloatBits) : CM FloatBits := if v.isNaN then pure v.quiet else m v k
    return (← s a, ← s b, ← s c, ← s d)
  let (a, b, c, d) ←
    if ge cd big then sc half
    else if lt cd scaleDown || (lt cd bigDivS &&
        ((lt a.fabs dblMin && lt b.fabs bigDivS) || (lt b.fabs dblMin && lt a.fabs bigDivS))) then
      sc scaleUp
    else pure (a, b, c, d)
  let (x, y) ← do
    if lt c.fabs d.fabs then
      let r ← dv c d
      let den ← ma c r d
      if gt r.fabs dblMin then
        pure (← dv (← ma a r b) den, ← dv (← ma b r a.neg) den)
      else
        pure (← dv (← ma c (← dv a d) b) den, ← dv (← ma c (← dv b d) a.neg) den)
    else
      let r ← dv d c
      let den ← ma d r c
      if gt r.fabs dblMin then
        pure (← dv (← ma b r a) den, ← dv (← ms a r b) den)
      else
        pure (← dv (← ma d (← dv b c) a) den, ← dv (← ms d (← dv a c) b) den)
  divRecoverM o a b c d x y

def divDouble (a64 : Bool) (a b c d : FloatBits) : FloatBits × FloatBits :=
  (divDoubleM a64 (Ops.default a64) a b c d).run' 0

end LeanCFrontend.Float.Complex
