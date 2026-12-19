/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import X86Float

/-!
# The x87 extended interface

`long double` on x86-64 is the x87 80-bit extended format: bit 79 the
sign, bits 78–64 the biased exponent (bias 16383), bit 63 the explicit
integer bit, bits 62–0 the fraction. GCC computes with it on the x87 unit
under Linux's default precision control (64-bit significand, round to
nearest even). Its model is `lean-hardware-float`'s (milestones 20a to 20c,
its issue #57): the encodings and conversions of `X86Float.X87`, the
instructions with their status flags (`X86Float.X87.arithReg`, `fsqrt`,
`fma`, `compare`, `fst32`, `fld32`, …), and the C view of `long double`
`X86Float.C.LongDouble`, the instructions in the default environment. The
frontend never computes with x87 values itself. Every x87 computation the
frontend needs (`LeanCFrontend/Float/CView.lean`, `LeanCFrontend/Float/Fenv.lean`,
the literal conversion, and through them the interpreter, the constant
folder and the checker) goes through the operations `x87.add` and the
others below, and the `…With` operations of the floating-point environment
at the end of this file. They call the library's value-level x87 API
(`X86Float.X87.Ext`, on the encoding's two words), whose `@[csimp]` hooks
(`X86Float/X87/Fast/Csimp.lean`) make compiled code run the library's
integer implementation `X86Float.X87.Fast` rather than the
specification; the comparison is `X87.Fast.compare` itself.

How each operation is the library's:

* classification: `X86Float.C.LongDouble.isnan`, `isinf`, `isfinite`,
  `fpclassify` (the `fxam` classes as the comparisons see them: an
  unsupported encoding, an unnormal, a pseudo-infinity or a pseudo-NaN, is
  a NaN; a pseudo-denormal is a finite nonzero value);
* `+ - * /`, `sqrt` and `fma`: `C.LongDouble.add` … `fma`, that is `fadd`,
  `fsub`, `fmul`, `fdiv` and `fsqrt` at round to nearest
  (`C.LongDouble.add_eq_fadd` and the others) and the library's correctly
  rounded `X87.fma`;
* the order: `X87.compare` (as `fucomi`) of the two register operands,
  computed by `X87.Fast.compare` (`x87.cmp_eq_spec`);
* conversions: `C.LongDouble.ofFloat`/`ofDouble` (`fld m32fp`,
  `fld m64fp`, exact), `toFloat`/`toDouble` (`fstp`, rounded to nearest);
  from and to binary128, which no target pairs with the x87 format,
  `X87.fldFrom` and `X87.fstTo` at `Format.binary128`;
* integers: `X87.Ext.ofInt`, that is `X87.ofInt` (correctly rounded,
  whatever the magnitude), and the truncation `X87.toInt?` of the
  operand's value (`XBits.operand`);
* the exact value: the operand's value decoded (`IEEEFloat.decode`);
* rounding an exact ratio (`ofRatio`, and the literals of
  `LeanCFrontend/Float/Literal.lean`): the library's generic rounding at
  `Format.x87` (`IEEEFloat.LitConv.roundQBits`, `IEEEFloat.ofDecimal`,
  `ofHex`), and the canonical encoding of the result (`X87.ofCanon`).

"Rounded" means correctly rounded to the 64-bit significand and the
format's exponent range (subnormals included), to nearest with ties to
even, as the x87 unit rounds under the default precision and rounding
control. NaN results follow the x87 unit's rules (an invalid operation
gives the negative quiet "real indefinite" `0xffff_c000000000000000`; of
NaN operands, the larger significand, quietened). Unsupported encodings
are invalid operands, as on the x87 unit: an arithmetic operation gives
the indefinite, a comparison is unordered.
-/

namespace LeanCFrontend.Float

open IEEEFloat (Format Bits Flags RoundingMode XBits)

open X86Float

/-- An x87 extended bit pattern (the library's `X87.F80`, which is
`BitVec 80`). -/
abbrev X87Bits := X87.F80

/-- The value an x87 operation reads from `b` (`XBits.operand`): a
canonical encoding itself, a pseudo-denormal as the normal of biased
exponent 1 with its fraction (the same value); `none` for an unsupported
encoding. The flag says whether reading it raises the denormal-operand
exception. -/
def x87Operand (b : X87Bits) : Option (Bits Format.x87 × Bool) := XBits.operand (f := Format.x87) b

/-- Whether `b` is an unsupported encoding (an unnormal, a pseudo-infinity
or a pseudo-NaN), which every x87 operation rejects as an invalid
operand. -/
def x87Unsupported (b : X87Bits) : Bool := (x87Operand b).isNone

/-- The exact value of an operand value. -/
def x87SigExp (b : Bits Format.x87) : Option (Bool × Nat × Int) :=
  match IEEEFloat.decode b with
  | v@(.finite s ..) => some (s, v.sig, v.qexp)
  | _ => none

/-! ## The operations on x87 extended values the frontend needs

Each is `lean-hardware-float`'s (see the module documentation). -/

/-- The first component of a pair, as a definition of regular height (a
projection has an `abbrev` hint): the kernel compares `pairFst p` with a
term of greater height by unfolding the other term first, so it never
reduces the projection of a stuck x87 instruction (see
`x87ToBinary128With_nearest`). -/
def pairFst {α β : Type} (p : α × β) : α := p.1

theorem pairFst_eq {α β : Type} (p : α × β) : pairFst p = p.1 := rfl

namespace x87

/-- Classification (an unsupported encoding is a NaN for `isNaN`, as the
comparisons treat it as one; for `isSNaN` too, since every operation
rejects it as invalid). `isNaN` is `X86Float.C.LongDouble.isnan`
(`x87.isNaN_eq`), stated on the operand's value so that proofs about it
need not compare classifications. -/
def isNaN (b : X87Bits) : Bool :=
  (X86Float.C.LongDouble.value? (.ofBits b)).all (Bits.isNaN (f := Format.x87))
def isSNaN (b : X87Bits) : Bool :=
  (X86Float.C.LongDouble.value? (.ofBits b)).all (Bits.isSNaN (f := Format.x87))
def isInf (b : X87Bits) : Bool := X86Float.C.LongDouble.isinf (.ofBits b)
def isZero (b : X87Bits) : Bool := X86Float.C.LongDouble.fpclassify (.ofBits b) == .zero
def isFinite (b : X87Bits) : Bool := X86Float.C.LongDouble.isfinite (.ofBits b)

/-- `x + y`, `x - y`, `x * y`, `x / y`, `sqrt x` and `fma x y z` (one
rounding), rounded. -/
def add (x y : X87Bits) : X87Bits := (X86Float.C.LongDouble.add (.ofBits x) (.ofBits y)).toBits
def sub (x y : X87Bits) : X87Bits := (X86Float.C.LongDouble.sub (.ofBits x) (.ofBits y)).toBits
def mul (x y : X87Bits) : X87Bits := (X86Float.C.LongDouble.mul (.ofBits x) (.ofBits y)).toBits
def div (x y : X87Bits) : X87Bits := (X86Float.C.LongDouble.div (.ofBits x) (.ofBits y)).toBits
def sqrt (x : X87Bits) : X87Bits := (X86Float.C.LongDouble.sqrt (.ofBits x)).toBits
def fma (x y z : X87Bits) : X87Bits :=
  (X86Float.C.LongDouble.fma (.ofBits x) (.ofBits y) (.ofBits z)).toBits

/-- The IEEE order of `x` and `y` (`unordered` if either is a NaN or
unsupported): `fucomi`'s, through the library's integer comparison
`X87.Fast.compare`, which is `X87.compare` (`X87.Fast.compare_eq_spec`,
`x87.cmp_eq_spec`). -/
def cmp (x y : X87Bits) : IEEEFloat.Spec.Cmp :=
  pairFst (X87.Fast.compare false (X87.reg x) (X87.reg y))

/-- `cmp` is the specification's comparison of the two register operands. -/
theorem cmp_eq_spec (x y : X87Bits) : cmp x y = (X87.compare false (X87.reg x) (X87.reg y)).1 := by
  rewrite [← pairFst_eq]; unfold cmp; rw [X87.Fast.compare_eq_spec]

/-- Exact conversions from binary32 and binary64 (`fld`), and the rounded
one from binary128. -/
def ofBinary32 (a : BitVec 32) : X87Bits := (X86Float.C.LongDouble.ofFloat (.ofBits a)).toBits
def ofBinary64 (a : BitVec 64) : X87Bits := (X86Float.C.LongDouble.ofDouble (.ofBits a)).toBits
def ofBinary128 (a : BitVec 128) : X87Bits := (X87.fldFrom Format.binary128 a).1

/-- Rounded conversions to binary32 and binary64 (`fstp`), and the exact
one to binary128. -/
def toBinary32 (b : X87Bits) : BitVec 32 := (X86Float.C.LongDouble.toFloat (.ofBits b)).toBits
def toBinary64 (b : X87Bits) : BitVec 64 := (X86Float.C.LongDouble.toDouble (.ofBits b)).toBits
def toBinary128 (b : X87Bits) : BitVec 128 := pairFst (X87.fstTo Format.binary128 .nearestEven b)

/-- An integer, of any magnitude (an `__int128` too), rounded. -/
def ofInt (n : Int) : X87Bits := (X87.Ext.ofInt n).toBits

/-- The value truncated toward zero, when that is in `[lo, hi]`; `none`
for NaNs, infinities, unsupported encodings and values out of range: the
library's integer implementation `X87.Ref.toInt?` of its specification
form `X87.toInt?` (`X87.Ref.toInt?_eq_spec`). -/
def toInt? (lo hi : Int) (b : X87Bits) : Option Int := X87.Ref.toInt? lo hi b

/-- The exact value of a finite value as `(-1)^s × m × 2^e`; `none` for
infinities, NaNs and unsupported encodings. -/
def toSigExp? (b : X87Bits) : Option (Bool × Nat × Int) :=
  (X86Float.C.LongDouble.value? (.ofBits b)).bind x87SigExp

/-- The rounding of the exact value `n / d` (`d > 0`), positive. -/
def ofRatio (n d : Nat) : X87Bits :=
  X87.ofCanon (IEEEFloat.LitConv.roundQBits Format.x87 .nearestEven false n d 0).1

/-- A value's classification is `.nan` exactly for NaNs. -/
theorem fpclassify_nan {f : Format} (a : Bits f) :
    (IEEEFloat.C.fpclassify a == .nan) = a.isNaN := by
  unfold IEEEFloat.C.fpclassify Bits.cls Bits.isNaN
  generalize IEEEFloat.decode a = v
  cases v with
  | finite s be m => simp only [IEEEFloat.Value.cls, IEEEFloat.Value.isNaN]; split <;> (try split) <;> rfl
  | inf s => rfl
  | nan s m => simp only [IEEEFloat.Value.cls, IEEEFloat.Value.isNaN]; split <;> rfl

private theorem isNaN_op (o : Option (Bits Format.x87 × Bool)) :
    (Option.map Prod.fst o).all (Bits.isNaN (f := Format.x87)) =
      (X86Float.C.LongDouble.fpclassifyOp o == .nan) := by
  rcases o with _ | ⟨a, d⟩
  · exact rfl
  · have e : X86Float.C.LongDouble.fpclassifyOp (some (a, d)) = IEEEFloat.C.fpclassify a := rfl
    rewrite [Option.map_some, Option.all_some, e, fpclassify_nan]; exact rfl

/-- `isNaN` is the C view's `isnanl` (`X86Float.C.LongDouble.isnan`, which
is `fpclassify b == .nan`). -/
theorem isNaN_eq (b : X87Bits) : isNaN b = (X86Float.C.LongDouble.fpclassify (.ofBits b) == .nan) := by
  unfold isNaN X86Float.C.LongDouble.value? X86Float.C.LongDouble.fpclassify
  rewrite [X87.Ext.toBits_ofBits]
  exact isNaN_op (XBits.operand b)

end x87

/-! ## The floating-point environment

The x87 instructions in a rounding mode, with the exceptions they raise
(`#pragma STDC FENV_ACCESS ON`, `LeanCFrontend/Float/Fenv.lean`): the
rounding control is the mode, precision control stays extended and every
exception masked. At `.nearestEven` each gives the value of the
default-environment operation of `x87` above (`x87BinWith_add` … and the
`_nearest` theorems below, from the library's `X86Float.C.LongDouble.add_eq_fadd`,
`sub_eq_fsub`, `mul_eq_fmul`, `div_eq_fdiv`, `sqrt_eq_fsqrt`, `fma_eq_x87`,
`toFloat_eq_fst32` and `toDouble_eq_fst64`). -/

/-- The library's x87 instruction of `+ - * /`. -/
inductive X87Op where
  | add | sub | mul | div

/-- The instruction's operation. -/
def X87Op.arith : X87Op → X87.ArithOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div

/-- `x op y` in the mode `rm`, with its flags (`fadd` … `fdiv`). -/
def x87BinWith (rm : RoundingMode) (op : X87Op) (x y : X87Bits) : X87Bits × Flags :=
  let r := X87.Ext.arithWith op.arith rm (.ofBits x) (.ofBits y)
  (r.1.toBits, r.2.flags)

/-- `sqrt x` in `rm` (`fsqrt`). -/
def x87SqrtWith (rm : RoundingMode) (x : X87Bits) : X87Bits × Flags :=
  let r := X87.Ext.sqrtWith rm (.ofBits x); (r.1.toBits, r.2.flags)

/-- `fma x y z` in `rm` (the library's `X87.fma`). -/
def x87FmaWith (rm : RoundingMode) (x y z : X87Bits) : X87Bits × Flags :=
  let r := X87.Ext.fmaWith rm (.ofBits x) (.ofBits y) (.ofBits z); (r.1.toBits, r.2.flags)

/-- From binary32, binary64 and binary128 (`fld`; exact from the first
two, invalid for a signalling NaN). -/
def x87OfBinary32With (a : BitVec 32) : X87Bits × Flags :=
  let r := X87.Ext.ofF32With (.ofBits a); (r.1.toBits, r.2.flags)
def x87OfBinary64With (a : BitVec 64) : X87Bits × Flags :=
  let r := X87.Ext.ofF64With (.ofBits a); (r.1.toBits, r.2.flags)
def x87OfBinary128With (rm : RoundingMode) (a : BitVec 128) : X87Bits × Flags :=
  -- (`fldFrom` rounds to nearest; a binary128 value converted to the x87
  -- format in another mode is the generic conversion's.)
  if rm == .nearestEven then let r := X87.fldFrom Format.binary128 a; (r.1, r.2.flags)
  else
    let r := IEEEFloat.Spec.convert x87Policy rm Format.binary128 Format.x87 a
    (X87.ofCanon r.1, r.2)

/-- To binary32, binary64 and binary128 in `rm` (`fstp`). -/
def x87ToBinary32With (rm : RoundingMode) (b : X87Bits) : BitVec 32 × Flags :=
  let r := X87.Ext.toF32With rm (.ofBits b); (r.1.toBits, r.2.flags)
def x87ToBinary64With (rm : RoundingMode) (b : X87Bits) : BitVec 64 × Flags :=
  let r := X87.Ext.toF64With rm (.ofBits b); (r.1.toBits, r.2.flags)
def x87ToBinary128With (rm : RoundingMode) (b : X87Bits) : BitVec 128 × Flags :=
  let r := X87.fstTo Format.binary128 rm b; (r.1, r.2.flags)

/-- An integer rounded in `rm` (`fild`, or the run-time library's
conversion of an `__int128`). -/
def x87OfIntWith (rm : RoundingMode) (n : Int) : X87Bits × Flags :=
  let r := X87.Ext.ofIntWith rm n; (r.1.toBits, r.2.flags)

/-! ### At round to nearest

Each of the operations above in `.nearestEven` gives the value of the
default-environment operation of `x87`. (The proofs rewrite until both sides are the same
term: the kernel must never compare a pair, or a `BEq.beq` term, with a
stuck x87 instruction, which makes it reduce the instruction on a
variable operand without end; for the conversion to binary128, which no
target pairs with the x87 format, `x87.toBinary128` is stated with
`pairFst` for that reason, lean-c-frontend#132.) -/

private theorem fst_pair {α β : Type} (a : α) (b : β) : (a, b).1 = a := rfl
-- (Stated on a variable pair, so that the kernel never reduces a projection
-- of a stuck x87 store.)
private theorem pair32 (r : BitVec 32 × X87.Status) :
    ((IEEEFloat.F32.ofBits r.1, r.2).1.toBits, (IEEEFloat.F32.ofBits r.1, r.2).2.flags) =
      (r.1, r.2.flags) := rfl
private theorem pair64 (r : BitVec 64 × X87.Status) :
    ((IEEEFloat.F64.ofBits r.1, r.2).1.toBits, (IEEEFloat.F64.ofBits r.1, r.2).2.flags) =
      (r.1, r.2.flags) := rfl

private theorem fst_toBits32 (r : BitVec 32 × X87.Status) :
    r.1 = (IEEEFloat.F32.ofBits r.1, r.2).1.toBits := rfl
private theorem fst_toBits64 (r : BitVec 64 × X87.Status) :
    r.1 = (IEEEFloat.F64.ofBits r.1, r.2).1.toBits := rfl

private theorem binWith_eq (rm : RoundingMode) (op : X87Op) (x y : X87Bits) :
    x87BinWith rm op x y =
      ((X87.arithReg op.arith rm x y).1, (X87.arithReg op.arith rm x y).2.flags) := by
  simp only [x87BinWith, X87.Ext.arithWith, X87.Ext.lift_fst, X87.Ext.lift_snd, X87.Ext.toBits_ofBits]

theorem x87BinWith_add (x y : X87Bits) : (x87BinWith .nearestEven .add x y).1 = x87.add x y := by
  rewrite [binWith_eq, fst_pair, X87Op.arith, x87.add, C.LongDouble.add_eq_fadd]
  simp only [X87.Ext.add, X87.Ext.addWith, X87.Ext.arithWith, X87.Ext.lift_fst, X87.Ext.toBits_ofBits]
theorem x87BinWith_sub (x y : X87Bits) : (x87BinWith .nearestEven .sub x y).1 = x87.sub x y := by
  rewrite [binWith_eq, fst_pair, X87Op.arith, x87.sub, C.LongDouble.sub_eq_fsub]
  simp only [X87.Ext.sub, X87.Ext.subWith, X87.Ext.arithWith, X87.Ext.lift_fst, X87.Ext.toBits_ofBits]
theorem x87BinWith_mul (x y : X87Bits) : (x87BinWith .nearestEven .mul x y).1 = x87.mul x y := by
  rewrite [binWith_eq, fst_pair, X87Op.arith, x87.mul, C.LongDouble.mul_eq_fmul]
  simp only [X87.Ext.mul, X87.Ext.mulWith, X87.Ext.arithWith, X87.Ext.lift_fst, X87.Ext.toBits_ofBits]
theorem x87BinWith_div (x y : X87Bits) : (x87BinWith .nearestEven .div x y).1 = x87.div x y := by
  rewrite [binWith_eq, fst_pair, X87Op.arith, x87.div, C.LongDouble.div_eq_fdiv]
  simp only [X87.Ext.div, X87.Ext.divWith, X87.Ext.arithWith, X87.Ext.lift_fst, X87.Ext.toBits_ofBits]

theorem x87SqrtWith_nearest (x : X87Bits) : (x87SqrtWith .nearestEven x).1 = x87.sqrt x := by
  have e : x87SqrtWith .nearestEven x =
      ((X87.fsqrt .nearestEven x).1, (X87.fsqrt .nearestEven x).2.flags) := by
    show ((X87.Ext.sqrtWith .nearestEven (.ofBits x)).1.toBits,
      (X87.Ext.sqrtWith .nearestEven (.ofBits x)).2.flags) = _
    rewrite [X87.Ext.sqrtWith, X87.Ext.lift_fst, X87.Ext.lift_snd]
    simp only [X87.Ext.toBits_ofBits]
  rewrite [e, fst_pair, x87.sqrt, C.LongDouble.sqrt_eq_fsqrt]
  simp only [X87.Ext.sqrt, X87.Ext.sqrtWith, X87.Ext.lift_fst, X87.Ext.toBits_ofBits]

theorem x87FmaWith_nearest (x y z : X87Bits) :
    (x87FmaWith .nearestEven x y z).1 = x87.fma x y z := by
  have e : x87FmaWith .nearestEven x y z =
      ((X87.fma .nearestEven x y z).1, (X87.fma .nearestEven x y z).2.flags) := by
    show ((X87.Ext.fmaWith .nearestEven (.ofBits x) (.ofBits y) (.ofBits z)).1.toBits,
      (X87.Ext.fmaWith .nearestEven (.ofBits x) (.ofBits y) (.ofBits z)).2.flags) = _
    rewrite [X87.Ext.fmaWith, X87.Ext.lift_fst, X87.Ext.lift_snd]
    simp only [X87.Ext.toBits_ofBits]
  rewrite [e, fst_pair, x87.fma, C.LongDouble.fma_eq_x87]
  simp only [X87.Ext.fma, X87.Ext.fmaWith, X87.Ext.lift_fst, X87.Ext.toBits_ofBits]

theorem x87OfBinary32With_fst (a : BitVec 32) : (x87OfBinary32With a).1 = x87.ofBinary32 a := by
  have e : x87OfBinary32With a = ((X87.fld32 a).1, (X87.fld32 a).2.flags) := by
    simp only [x87OfBinary32With, X87.Ext.ofF32With, X87.Ext.lift_fst, X87.Ext.lift_snd,
      X87.Ext.toBits_ofBits, IEEEFloat.F32.toBits_ofBits]
  rewrite [e, fst_pair, x87.ofBinary32, C.LongDouble.ofFloat, X87.Ext.ofF32, X87.Ext.ofF32With,
    X87.Ext.lift_fst, X87.Ext.toBits_ofBits, IEEEFloat.F32.toBits_ofBits]
  exact rfl

theorem x87OfBinary64With_fst (a : BitVec 64) : (x87OfBinary64With a).1 = x87.ofBinary64 a := by
  have e : x87OfBinary64With a = ((X87.fld64 a).1, (X87.fld64 a).2.flags) := by
    simp only [x87OfBinary64With, X87.Ext.ofF64With, X87.Ext.lift_fst, X87.Ext.lift_snd,
      X87.Ext.toBits_ofBits, IEEEFloat.F64.toBits_ofBits]
  rewrite [e, fst_pair, x87.ofBinary64, C.LongDouble.ofDouble, X87.Ext.ofF64, X87.Ext.ofF64With,
    X87.Ext.lift_fst, X87.Ext.toBits_ofBits, IEEEFloat.F64.toBits_ofBits]
  exact rfl

theorem x87OfBinary128With_nearest (a : BitVec 128) :
    (x87OfBinary128With .nearestEven a).1 = x87.ofBinary128 a := by
  have e : x87OfBinary128With .nearestEven a =
      ((X87.fldFrom Format.binary128 a).1, (X87.fldFrom Format.binary128 a).2.flags) := by
    unfold x87OfBinary128With; rfl
  rewrite [e, fst_pair, x87.ofBinary128]; exact rfl

theorem x87ToBinary32With_nearest (b : X87Bits) :
    (x87ToBinary32With .nearestEven b).1 = x87.toBinary32 b := by
  have e : x87ToBinary32With .nearestEven b =
      ((X87.fst32 .nearestEven b).1, (X87.fst32 .nearestEven b).2.flags) := by
    show ((X87.Ext.toF32With .nearestEven (.ofBits b)).1.toBits,
      (X87.Ext.toF32With .nearestEven (.ofBits b)).2.flags) = _
    rewrite [X87.Ext.toF32With, X87.Ext.toBits_ofBits]
    exact pair32 _
  rewrite [e, fst_pair, x87.toBinary32, C.LongDouble.toFloat_eq_fst32, X87.Ext.toF32, X87.Ext.toF32With,
    X87.Ext.toBits_ofBits]
  exact fst_toBits32 _

theorem x87ToBinary64With_nearest (b : X87Bits) :
    (x87ToBinary64With .nearestEven b).1 = x87.toBinary64 b := by
  have e : x87ToBinary64With .nearestEven b =
      ((X87.fst64 .nearestEven b).1, (X87.fst64 .nearestEven b).2.flags) := by
    show ((X87.Ext.toF64With .nearestEven (.ofBits b)).1.toBits,
      (X87.Ext.toF64With .nearestEven (.ofBits b)).2.flags) = _
    rewrite [X87.Ext.toF64With, X87.Ext.toBits_ofBits]
    exact pair64 _
  rewrite [e, fst_pair, x87.toBinary64, C.LongDouble.toDouble_eq_fst64, X87.Ext.toF64, X87.Ext.toF64With,
    X87.Ext.toBits_ofBits]
  exact fst_toBits64 _

theorem x87OfIntWith_nearest (n : Int) : (x87OfIntWith .nearestEven n).1 = x87.ofInt n := by
  have e : x87OfIntWith .nearestEven n =
      ((X87.ofInt .nearestEven n).1, (X87.ofInt .nearestEven n).2.flags) := by
    show ((X87.Ext.ofIntWith .nearestEven n).1.toBits,
      (X87.Ext.ofIntWith .nearestEven n).2.flags) = _
    rewrite [X87.Ext.ofIntWith, X87.Ext.lift_fst, X87.Ext.lift_snd]
    simp only [X87.Ext.toBits_ofBits]
  rewrite [e, fst_pair, x87.ofInt, X87.Ext.ofInt, X87.Ext.ofIntWith, X87.Ext.lift_fst,
    X87.Ext.toBits_ofBits]
  rfl

theorem x87ToBinary128With_nearest (b : X87Bits) :
    (x87ToBinary128With .nearestEven b).1 = x87.toBinary128 b := by
  have e : x87ToBinary128With .nearestEven b =
      ((X87.fstTo Format.binary128 .nearestEven b).1,
        (X87.fstTo Format.binary128 .nearestEven b).2.flags) := by
    unfold x87ToBinary128With; rfl
  rewrite [e, fst_pair (α := BitVec 128) (β := Flags) (X87.fstTo Format.binary128 .nearestEven b).1
      (X87.fstTo Format.binary128 .nearestEven b).2.flags,
    ← pairFst_eq]
  exact rfl

end LeanCFrontend.Float
