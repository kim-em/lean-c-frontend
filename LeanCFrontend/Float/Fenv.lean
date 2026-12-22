/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Float.CView

/-!
# Floating-point operations in a rounding mode, with their exceptions

The operations of `#pragma STDC FENV_ACCESS ON` code (`docs/INTERP.md`,
*The floating-point environment*): each rounds in a given rounding mode and
gives the exceptions it raises (C11 7.6, F.3), through `lean-hardware-float`'s
instructions with an explicit environment: the SSE ones (`X86Float.F32`,
`F64`, `…With rm`) on x86-64, and the A64 ones (`AArch64Float.F32`, `F64`,
`…With rm`, under an FPCR whose only non-zero field is the rounding mode,
`(a64Env rm).mode`) on AArch64. In the mode `.nearestEven` each gives the value of the
default-environment operation of `LeanCFrontend.Float.CView` (the C view is the
projection of the same instruction), so that the same code computes the
values outside the pragma's scope and inside it.

The exceptions are C's five (7.6p6), as a bit mask (`Exc`); the x86
denormal flag, which C does not name, is dropped. binary128 `long double`
(AArch64), whose operations GCC calls its run-time library for, and the
integer conversions outside the 64-bit range (run-time library calls too)
are computed by the library's reference operations (`IEEEFloat.Ref`) in
the rounding mode, at the policy of `FloatBits.softFloat128Policy` and of
the target: the run-time library rounds in the dynamic mode and raises the
exceptions as the instructions would (black-box tests,
`tests/aarch64/fenv`). x87 extended `long double` (x86-64) is computed
by the library's x87 instructions with the rounding control set to the
mode (`LeanCFrontend.Float.x87BinWith` and the others,
`LeanCFrontend/Float/X87.lean`), whose status flags (the denormal-operand
flag dropped) are the exceptions.
-/

namespace LeanCFrontend.Float.Fenv

open IEEEFloat (RoundingMode Flags)
open LeanCFrontend.Ast (FloatBits)
open LeanCFrontend.Ast.FloatBits (binary32 binary64)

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
private def r128 (p : BitVec 128 × Flags) : FloatBits × Exc := (FloatBits.binary128 p.1, ofFlags p.2)
private def r80 (p : BitVec 80 × Flags) : FloatBits × Exc := (FloatBits.x87Extended p.1, ofFlags p.2)
/-- The same, for a result of the library's value-level API (`IEEEFloat.F32`, `F64`). -/
private def v32 (p : IEEEFloat.F32 × Flags) : FloatBits × Exc := r32 (p.1.toBits, p.2)
private def v64 (p : IEEEFloat.F64 × Flags) : FloatBits × Exc := r64 (p.1.toBits, p.2)

/-- The policy of binary128 arithmetic. -/
private abbrev P128 : IEEEFloat.Policy := FloatBits.softFloat128Policy
private abbrev q : IEEEFloat.Format := IEEEFloat.Format.binary128

/-- The binary operations `+ - * /`. -/
inductive Op where
  | add | sub | mul | div
  deriving BEq, Inhabited

/-- `x op y` rounded in `rm`, and its exceptions. -/
def binop (a64 : Bool) (rm : RoundingMode) (op : Op) : FloatBits → FloatBits → Option (FloatBits × Exc)
  | binary32 x, binary32 y =>
    some <| v32 <| if a64 then
      let rm := (a64Env rm).mode
      match op with
      | .add => AArch64Float.F32.addWith rm (.ofBits x) (.ofBits y)
      | .sub => AArch64Float.F32.subWith rm (.ofBits x) (.ofBits y)
      | .mul => AArch64Float.F32.mulWith rm (.ofBits x) (.ofBits y)
      | .div => AArch64Float.F32.divWith rm (.ofBits x) (.ofBits y)
    else match op with
      | .add => X86Float.F32.addWith rm (.ofBits x) (.ofBits y)
      | .sub => X86Float.F32.subWith rm (.ofBits x) (.ofBits y)
      | .mul => X86Float.F32.mulWith rm (.ofBits x) (.ofBits y)
      | .div => X86Float.F32.divWith rm (.ofBits x) (.ofBits y)
  | binary64 x, binary64 y =>
    some <| v64 <| if a64 then
      let rm := (a64Env rm).mode
      match op with
      | .add => AArch64Float.F64.addWith rm (.ofBits x) (.ofBits y)
      | .sub => AArch64Float.F64.subWith rm (.ofBits x) (.ofBits y)
      | .mul => AArch64Float.F64.mulWith rm (.ofBits x) (.ofBits y)
      | .div => AArch64Float.F64.divWith rm (.ofBits x) (.ofBits y)
    else match op with
      | .add => X86Float.F64.addWith rm (.ofBits x) (.ofBits y)
      | .sub => X86Float.F64.subWith rm (.ofBits x) (.ofBits y)
      | .mul => X86Float.F64.mulWith rm (.ofBits x) (.ofBits y)
      | .div => X86Float.F64.divWith rm (.ofBits x) (.ofBits y)
  | .binary128 x, .binary128 y =>
    some <| r128 <| match op with
      | .add => IEEEFloat.Ref.add P128 q rm x y
      | .sub => IEEEFloat.Ref.sub P128 q rm x y
      | .mul => IEEEFloat.Ref.mul P128 q rm x y
      | .div => IEEEFloat.Ref.div P128 q rm x y
  | .x87Extended x, .x87Extended y =>
    some <| r80 <| x87BinWith rm (match op with
      | .add => .add | .sub => .sub | .mul => .mul | .div => .div) x y
  | _, _ => none

/-- `x × y + z` rounded once in `rm`, and its exceptions. -/
def fma (a64 : Bool) (rm : RoundingMode) : FloatBits → FloatBits → FloatBits → Option (FloatBits × Exc)
  | binary32 x, binary32 y, binary32 z =>
    some (v32 (if a64 then AArch64Float.F32.maddWith (a64Env rm).mode (.ofBits x) (.ofBits y) (.ofBits z)
      else X86Float.F32.fmaWith rm (.ofBits x) (.ofBits y) (.ofBits z)))
  | binary64 x, binary64 y, binary64 z =>
    some (v64 (if a64 then AArch64Float.F64.maddWith (a64Env rm).mode (.ofBits x) (.ofBits y) (.ofBits z)
      else X86Float.F64.fmaWith rm (.ofBits x) (.ofBits y) (.ofBits z)))
  | .binary128 x, .binary128 y, .binary128 z => some (r128 (IEEEFloat.Ref.fma P128 q rm x y z))
  | .x87Extended x, .x87Extended y, .x87Extended z => some (r80 (x87FmaWith rm x y z))
  | _, _, _ => none

/-- `sqrt(x)` rounded in `rm`, and its exceptions. -/
def sqrt (a64 : Bool) (rm : RoundingMode) : FloatBits → Option (FloatBits × Exc)
  | binary32 x =>
    some (v32 (if a64 then AArch64Float.F32.sqrtWith (a64Env rm).mode (.ofBits x)
      else X86Float.F32.sqrtWith rm (.ofBits x)))
  | binary64 x =>
    some (v64 (if a64 then AArch64Float.F64.sqrtWith (a64Env rm).mode (.ofBits x)
      else X86Float.F64.sqrtWith rm (.ofBits x)))
  | .binary128 x => some (r128 (IEEEFloat.Ref.sqrt P128 q rm x))
  | .x87Extended x => some (r80 (x87SqrtWith rm x))

/-- `v` converted to `fmt` (C11 6.3.1.5), rounded in `rm` when narrowing,
and its exceptions (invalid for a signalling NaN, even widening). -/
def convert (a64 : Bool) (rm : RoundingMode) (fmt : FloatFormat) (v : FloatBits) :
    Option (FloatBits × Exc) :=
  match fmt, v with
  | .binary32, binary64 b =>
    some (v32 (if a64 then AArch64Float.F64.toF32With (a64Env rm).mode (.ofBits b)
      else X86Float.F64.toF32With rm (.ofBits b)))
  | .binary64, binary32 b =>
    some (v64 (if a64 then AArch64Float.F32.toF64With (.ofBits b) else X86Float.F32.toF64With (.ofBits b)))
  | .binary32, binary32 _ | .binary64, binary64 _ | .binary128, .binary128 _
  | .x87Extended, .x87Extended _ => some (v, 0)
  | .binary128, binary32 b => some (r128 (IEEEFloat.Ref.convert P128 rm IEEEFloat.Format.binary32 q b))
  | .binary128, binary64 b => some (r128 (IEEEFloat.Ref.convert P128 rm IEEEFloat.Format.binary64 q b))
  | .binary32, .binary128 b => some (r32 (IEEEFloat.Ref.convert P128 rm q IEEEFloat.Format.binary32 b))
  | .binary64, .binary128 b => some (r64 (IEEEFloat.Ref.convert P128 rm q IEEEFloat.Format.binary64 b))
  | .x87Extended, binary32 b => some (r80 (x87OfBinary32With b))
  | .x87Extended, binary64 b => some (r80 (x87OfBinary64With b))
  | .x87Extended, .binary128 b => some (r80 (x87OfBinary128With rm b))
  | .binary32, .x87Extended b => some (r32 (x87ToBinary32With rm b))
  | .binary64, .x87Extended b => some (r64 (x87ToBinary64With rm b))
  | .binary128, .x87Extended b => some (r128 (x87ToBinary128With rm b))

/-- The integer `n` converted to `fmt` (C11 6.3.1.4p2), rounded in `rm`,
and its exceptions (inexact when it is not representable). -/
def ofInt (a64 : Bool) (rm : RoundingMode) (fmt : FloatFormat) (n : Int) : Option (FloatBits × Exc) :=
  let signed := -2 ^ 63 ≤ n && n < 2 ^ 63
  let unsigned := 2 ^ 63 ≤ n && n < 2 ^ 64
  -- (As `FloatBits.ofInt`: no policy choice matters for an integer.)
  let pol := X86Float.x86Policy
  if fmt == .binary128 then some (r128 (IEEEFloat.Ref.ofInt P128 q rm n)) else
  -- (x87: `fild`, exact, for the 64-bit integers; the run-time library's
  -- conversion, rounded in the mode, outside them.)
  if fmt == .x87Extended then some (r80 (x87OfIntWith rm n)) else
  if !(signed || unsigned) then
    -- (Outside the 64-bit range: a run-time library call.)
    match fmt with
    | .binary32 => some (r32 (IEEEFloat.Ref.ofInt pol IEEEFloat.Format.binary32 rm n))
    | .binary64 => some (r64 (IEEEFloat.Ref.ofInt pol IEEEFloat.Format.binary64 rm n))
    | _ => none
  else
  let b := BitVec.ofInt 64 n
  match fmt with
  | .binary32 =>
    some <| v32 <| if a64 then
      if signed then AArch64Float.F32.ofInt64With (a64Env rm).mode (.ofBitVec b)
      else AArch64Float.F32.ofUInt64With (a64Env rm).mode (.ofBitVec b)
    else if signed then X86Float.F32.ofInt64With rm (.ofBitVec b)
      else X86Float.F32.ofUInt64With rm (.ofBitVec b)
  | .binary64 =>
    some <| v64 <| if a64 then
      if signed then AArch64Float.F64.ofInt64With (a64Env rm).mode (.ofBitVec b)
      else AArch64Float.F64.ofUInt64With (a64Env rm).mode (.ofBitVec b)
    else if signed then X86Float.F64.ofInt64With rm (.ofBitVec b)
      else X86Float.F64.ofUInt64With rm (.ofBitVec b)
  | _ => none

/-- IEEE 754-2019's `minimum` and `maximum` (`number = false`) or
`minimumNumber` and `maximumNumber` (`number = true`) of `x` and `y`, the
lesser one, or the greater one with `max` (§9.6, `IEEEFloat.Spec.minimum`
and the others), at the target's policy, with its exceptions: invalid for a
signalling NaN operand, nothing else (the x86 denormal flag is dropped).
They do not round, so no mode is given. `float` and `double` only: these
are Clang's elementwise builtins on scalars (`Ast.Builtin.elementwise`). -/
def minMax (a64 : Bool) (number max : Bool) : FloatBits → FloatBits → Option (FloatBits × Exc)
  | binary32 x, binary32 y =>
    some (r32 (if a64 then op (AArch64Float.aarch64Policy {}) IEEEFloat.Format.binary32 x y
      else op X86Float.x86Policy IEEEFloat.Format.binary32 x y))
  | binary64 x, binary64 y =>
    some (r64 (if a64 then op (AArch64Float.aarch64Policy {}) IEEEFloat.Format.binary64 x y
      else op X86Float.x86Policy IEEEFloat.Format.binary64 x y))
  | _, _ => none
where
  op (P : IEEEFloat.Policy) (f : IEEEFloat.Format) (a b : IEEEFloat.Bits f) : IEEEFloat.Bits f × Flags :=
    if number then IEEEFloat.Spec.minMaxNumber754 P f max a b else IEEEFloat.Spec.minMax754 P f max a b

/-- The exceptions of a comparison of `x` and `y` (C11 F.3, F.9.3,
7.12.14): invalid for a NaN operand when `signalling` (the relational
operators), else only for a signalling NaN (`==`, `!=`, and a truth test,
which compares with zero). -/
def cmpExc (signalling : Bool) (x y : FloatBits) : Exc :=
  if (if signalling then x.isNaN || y.isNaN else x.isSNaN || y.isSNaN) then invalid else 0

/-- Whether the operations of a format are covered here: every format. -/
def covered : FloatBits → Bool
  | binary32 _ | binary64 _ | .binary128 _ | .x87Extended _ => true

end LeanCFrontend.Float.Fenv
