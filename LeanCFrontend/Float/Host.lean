/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import X86Float
import AArch64Float

/-!
# The integer implementation of the C views' arithmetic

In compiled code, `lean-hardware-float` runs binary32 and binary64
arithmetic in the default environment (`+ - * /`, `sqrt`, `fma` and the
conversions from integers) on the host FPU, through Lean core's `Float` and
`Float32` (its milestones 17 to 19, the "native path", `X86Float/Native.lean`
and `AArch64Float/Native.lean`). Its `@[csimp]` lemmas prove that the native
path gives the model's bits, but the proofs take the host to round to
nearest without flushing subnormals, and the host's floating-point controls
belong to the process (per thread), not to the frontend: an `LD_PRELOAD`
constructor calling `fesetround`, a library built with `-ffast-math`, or an
embedding process with native code changes them (lean-c-frontend#128). The
controls cannot be read without a foreign function, and testing them by computing
would raise the caller's exception flags (and trap where inexact traps are
enabled), so the frontend never uses the native path.

The `@[csimp]` lemmas below send every operation of the C views that
`LeanCFrontend/Float/CView.lean` (which imports this module) calls and that
has a native path to `lean-hardware-float`'s integer implementation
(`X86Float.Fast`, `AArch64Float.FastAPI`), which reads no host state. Each
is the library's own lemma that the C view's operation is the integer one;
declared here, after the library's native lemmas in every import order, it
wins over them in every module that imports this one. Nothing proved
changes. `tests/interp/host-fenv.sh` checks that the results do not depend
on the host's controls (docs/INTERP.md, *The host's floating-point
environment*).
-/

namespace LeanCFrontend.Float.Host

/-! ## x86-64 (`X86Float.C.Double` and `Single`) -/

@[csimp] theorem x86DoubleAdd_eq : @X86Float.C.Double.add = @X86Float.Fast.F64.add :=
  X86Float.C.Double.add_eq_fast
@[csimp] theorem x86DoubleSub_eq : @X86Float.C.Double.sub = @X86Float.Fast.F64.sub :=
  X86Float.C.Double.sub_eq_fast
@[csimp] theorem x86DoubleMul_eq : @X86Float.C.Double.mul = @X86Float.Fast.F64.mul :=
  X86Float.C.Double.mul_eq_fast
@[csimp] theorem x86DoubleDiv_eq : @X86Float.C.Double.div = @X86Float.Fast.F64.div :=
  X86Float.C.Double.div_eq_fast
@[csimp] theorem x86DoubleSqrt_eq : @X86Float.C.Double.sqrt = @X86Float.Fast.F64.sqrt :=
  X86Float.C.Double.sqrt_eq_fast
@[csimp] theorem x86DoubleFma_eq : @X86Float.C.Double.fma = @X86Float.Fast.F64.fma :=
  X86Float.C.Double.fma_eq_fast
@[csimp] theorem x86DoubleOfInt64_eq : @X86Float.C.Double.ofInt64 = @X86Float.Fast.F64.ofInt64 :=
  X86Float.C.Double.ofInt64_eq_fast

@[csimp] theorem x86SingleAdd_eq : @X86Float.C.Single.add = @X86Float.Fast.F32.add :=
  X86Float.C.Single.add_eq_fast
@[csimp] theorem x86SingleSub_eq : @X86Float.C.Single.sub = @X86Float.Fast.F32.sub :=
  X86Float.C.Single.sub_eq_fast
@[csimp] theorem x86SingleMul_eq : @X86Float.C.Single.mul = @X86Float.Fast.F32.mul :=
  X86Float.C.Single.mul_eq_fast
@[csimp] theorem x86SingleDiv_eq : @X86Float.C.Single.div = @X86Float.Fast.F32.div :=
  X86Float.C.Single.div_eq_fast
@[csimp] theorem x86SingleSqrt_eq : @X86Float.C.Single.sqrt = @X86Float.Fast.F32.sqrt :=
  X86Float.C.Single.sqrt_eq_fast
@[csimp] theorem x86SingleFma_eq : @X86Float.C.Single.fma = @X86Float.Fast.F32.fma :=
  X86Float.C.Single.fma_eq_fast
@[csimp] theorem x86SingleOfInt64_eq : @X86Float.C.Single.ofInt64 = @X86Float.Fast.F32.ofInt64 :=
  X86Float.C.Single.ofInt64_eq_fast

/-! ## AArch64 (`AArch64Float.C.Double` and `Single`, the A64 operations) -/

@[csimp] theorem a64DoubleAdd_eq : @AArch64Float.C.Double.add = @AArch64Float.FastAPI.F64.add := by
  funext a b; unfold AArch64Float.C.Double.add; rw [AArch64Float.F64.add_eq_fast]
@[csimp] theorem a64DoubleSub_eq : @AArch64Float.C.Double.sub = @AArch64Float.FastAPI.F64.sub := by
  funext a b; unfold AArch64Float.C.Double.sub; rw [AArch64Float.F64.sub_eq_fast]
@[csimp] theorem a64DoubleMul_eq : @AArch64Float.C.Double.mul = @AArch64Float.FastAPI.F64.mul := by
  funext a b; unfold AArch64Float.C.Double.mul; rw [AArch64Float.F64.mul_eq_fast]
@[csimp] theorem a64DoubleDiv_eq : @AArch64Float.C.Double.div = @AArch64Float.FastAPI.F64.div := by
  funext a b; unfold AArch64Float.C.Double.div; rw [AArch64Float.F64.div_eq_fast]
@[csimp] theorem a64DoubleSqrt_eq : @AArch64Float.C.Double.sqrt = @AArch64Float.FastAPI.F64.sqrt := by
  funext a; unfold AArch64Float.C.Double.sqrt; rw [AArch64Float.F64.sqrt_eq_fast]
@[csimp] theorem a64DoubleFma_eq : @AArch64Float.C.Double.fma = @AArch64Float.FastAPI.F64.madd := by
  funext x y z; unfold AArch64Float.C.Double.fma; rw [AArch64Float.F64.madd_eq_fast]

@[csimp] theorem a64SingleAdd_eq : @AArch64Float.C.Single.add = @AArch64Float.FastAPI.F32.add := by
  funext a b; unfold AArch64Float.C.Single.add; rw [AArch64Float.F32.add_eq_fast]
@[csimp] theorem a64SingleSub_eq : @AArch64Float.C.Single.sub = @AArch64Float.FastAPI.F32.sub := by
  funext a b; unfold AArch64Float.C.Single.sub; rw [AArch64Float.F32.sub_eq_fast]
@[csimp] theorem a64SingleMul_eq : @AArch64Float.C.Single.mul = @AArch64Float.FastAPI.F32.mul := by
  funext a b; unfold AArch64Float.C.Single.mul; rw [AArch64Float.F32.mul_eq_fast]
@[csimp] theorem a64SingleDiv_eq : @AArch64Float.C.Single.div = @AArch64Float.FastAPI.F32.div := by
  funext a b; unfold AArch64Float.C.Single.div; rw [AArch64Float.F32.div_eq_fast]
@[csimp] theorem a64SingleSqrt_eq : @AArch64Float.C.Single.sqrt = @AArch64Float.FastAPI.F32.sqrt := by
  funext a; unfold AArch64Float.C.Single.sqrt; rw [AArch64Float.F32.sqrt_eq_fast]
@[csimp] theorem a64SingleFma_eq : @AArch64Float.C.Single.fma = @AArch64Float.FastAPI.F32.madd := by
  funext x y z; unfold AArch64Float.C.Single.fma; rw [AArch64Float.F32.madd_eq_fast]

end LeanCFrontend.Float.Host
