/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import CFrontend.Float.CView

/-!
# Floating-point operations in a rounding mode, with their exceptions

The operations of `#pragma STDC FENV_ACCESS ON` code (`docs/INTERP.md`,
*The floating-point environment*): each rounds in a given rounding mode and
gives the exceptions it raises (C11 7.6, F.3), through `lean-hardware-float`'s
instructions with an explicit environment: the SSE ones (`X86Float.F32`,
`F64`, `…With rm`) on x86-64, and the A64 ones (`AArch64Float.F32`, `F64`,
`…With env`, with an FPCR whose only non-zero field is the rounding mode) on
AArch64. In the mode `.nearestEven` each gives the value of the
default-environment operation of `CFrontend.Float.CView` (the C view is the
projection of the same instruction), so that the same code computes the
values outside the pragma's scope and inside it.

The exceptions are C's five (7.6p6), as a bit mask (`Exc`); the x86
denormal flag, which C does not name, is dropped. Only `float` and `double`
are covered: `none` for the other formats (binary128 `long double`, whose
operations GCC calls its run-time library for, and the x87 format), and
for the integer conversions outside the 64-bit range (GCC calls its
run-time library for those too).
-/

namespace CFrontend.Float.Fenv

open IEEEFloat (RoundingMode Flags)
open CFrontend.Ast (FloatBits)
open CFrontend.Ast.FloatBits (binary32 binary64)

/-- A set of C floating-point exceptions (C11 7.6p6), as a bit mask: bit 0
invalid, 1 divide-by-zero, 2 overflow, 3 underflow, 4 inexact. The
targets' `FE_*` values differ (`Interp.feMacro`). -/
abbrev Exc := Nat

def invalid : Exc := 1
def divByZero : Exc := 2
def overflow : Exc := 4
def underflow : Exc := 8
def inexact : Exc := 16
def all : Exc := 31

/-- The C exceptions among the library's flags. -/
def ofFlags (f : Flags) : Exc :=
  (if f.invalid then invalid else 0) ||| (if f.divByZero then divByZero else 0) |||
  (if f.overflow then overflow else 0) ||| (if f.underflow then underflow else 0) |||
  (if f.precision then inexact else 0)

/-- The A64 environment (FPCR) of a rounding mode: that mode, nothing
else. `.nearestAway`, which no C mode selects, is given as to nearest. -/
def a64Env (rm : RoundingMode) : AArch64Float.Env :=
  { rmode := match rm with
      | .up => .rp
      | .down => .rm
      | .towardZero => .rz
      | _ => .rn }

private def r32 (p : BitVec 32 × Flags) : FloatBits × Exc := (binary32 p.1, ofFlags p.2)
private def r64 (p : BitVec 64 × Flags) : FloatBits × Exc := (binary64 p.1, ofFlags p.2)

/-- The binary operations `+ - * /`. -/
inductive Op where
  | add | sub | mul | div
  deriving BEq, Inhabited

/-- `x op y` rounded in `rm`, and its exceptions. -/
def binop (a64 : Bool) (rm : RoundingMode) (op : Op) : FloatBits → FloatBits → Option (FloatBits × Exc)
  | binary32 x, binary32 y =>
    some <| r32 <| if a64 then
      let env := a64Env rm
      match op with
      | .add => AArch64Float.F32.addWith env x y
      | .sub => AArch64Float.F32.subWith env x y
      | .mul => AArch64Float.F32.mulWith env x y
      | .div => AArch64Float.F32.divWith env x y
    else match op with
      | .add => X86Float.F32.addWith rm x y
      | .sub => X86Float.F32.subWith rm x y
      | .mul => X86Float.F32.mulWith rm x y
      | .div => X86Float.F32.divWith rm x y
  | binary64 x, binary64 y =>
    some <| r64 <| if a64 then
      let env := a64Env rm
      match op with
      | .add => AArch64Float.F64.addWith env x y
      | .sub => AArch64Float.F64.subWith env x y
      | .mul => AArch64Float.F64.mulWith env x y
      | .div => AArch64Float.F64.divWith env x y
    else match op with
      | .add => X86Float.F64.addWith rm x y
      | .sub => X86Float.F64.subWith rm x y
      | .mul => X86Float.F64.mulWith rm x y
      | .div => X86Float.F64.divWith rm x y
  | _, _ => none

/-- `sqrt(x)` rounded in `rm`, and its exceptions. -/
def sqrt (a64 : Bool) (rm : RoundingMode) : FloatBits → Option (FloatBits × Exc)
  | binary32 x =>
    some (r32 (if a64 then AArch64Float.F32.sqrtWith (a64Env rm) x else X86Float.F32.sqrtWith rm x))
  | binary64 x =>
    some (r64 (if a64 then AArch64Float.F64.sqrtWith (a64Env rm) x else X86Float.F64.sqrtWith rm x))
  | _ => none

/-- `v` converted to `fmt` (C11 6.3.1.5), rounded in `rm` when narrowing,
and its exceptions (invalid for a signalling NaN, even widening). -/
def convert (a64 : Bool) (rm : RoundingMode) (fmt : FloatFormat) (v : FloatBits) :
    Option (FloatBits × Exc) :=
  match fmt, v with
  | .binary32, binary64 b =>
    some (r32 (if a64 then AArch64Float.F64.toF32With (a64Env rm) b else X86Float.F64.toF32With rm b))
  | .binary64, binary32 b =>
    some (r64 (if a64 then AArch64Float.F32.toF64With (a64Env rm) b else X86Float.F32.toF64With b))
  | .binary32, binary32 _ | .binary64, binary64 _ => some (v, 0)
  | _, _ => none

/-- The integer `n` converted to `fmt` (C11 6.3.1.4p2), rounded in `rm`,
and its exceptions (inexact when it is not representable): for `n` in the
range of `long` or `unsigned long`. -/
def ofInt (a64 : Bool) (rm : RoundingMode) (fmt : FloatFormat) (n : Int) : Option (FloatBits × Exc) :=
  let signed := -2 ^ 63 ≤ n && n < 2 ^ 63
  let unsigned := 2 ^ 63 ≤ n && n < 2 ^ 64
  if !(signed || unsigned) then none else
  let b := BitVec.ofInt 64 n
  match fmt with
  | .binary32 =>
    some <| r32 <| if a64 then
      if signed then AArch64Float.F32.ofInt64With (a64Env rm) b else AArch64Float.F32.ofUInt64With (a64Env rm) b
    else if signed then X86Float.F32.ofInt64With rm b else X86Float.F32.ofUInt64With rm b
  | .binary64 =>
    some <| r64 <| if a64 then
      if signed then AArch64Float.F64.ofInt64With (a64Env rm) b else AArch64Float.F64.ofUInt64With (a64Env rm) b
    else if signed then X86Float.F64.ofInt64With rm b else X86Float.F64.ofUInt64With rm b
  | _ => none

/-- The exceptions of a comparison of `x` and `y` (C11 F.3, F.9.3,
7.12.14): invalid for a NaN operand when `signalling` (the relational
operators), else only for a signalling NaN (`==`, `!=`, and a truth test,
which compares with zero). -/
def cmpExc (signalling : Bool) (x y : FloatBits) : Exc :=
  if (if signalling then x.isNaN || y.isNaN else x.isSNaN || y.isSNaN) then invalid else 0

/-- Whether the operations of a format are covered here. -/
def covered : FloatBits → Bool
  | binary32 _ | binary64 _ => true
  | _ => false

end CFrontend.Float.Fenv
