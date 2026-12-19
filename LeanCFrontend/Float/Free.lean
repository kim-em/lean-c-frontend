/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Float.CView

/-!
# Forced floating results

The interpreter reports whether a run executed a floating operation whose
result is free (`FloatBits.isFree`; `docs/INTERP.md`, *Free floating
results*). These theorems relate that test to `lean-hardware-float`'s
permitted-result relation of the C view (`IEEEFloat.C.BinOp.Permitted`,
`UnOp.Permitted`, `ConvertPermitted`): when `isFree` is false for an
operation the interpreter computes, the result the interpreter computed is
the only result C permits. The exact operations (`-x`, `fabs`, `copysign`,
`conj` and a conversion to the operand's own format) are never reported
free (`isFree_exact`): C permits exactly one result for every operand,
signalling NaNs included. Covered, on both targets: `+ - * /` and `sqrt`
of `float` and `double` (`arith32_forced`, `arith64_forced`,
`sqrt32_forced`, `sqrt64_forced`), `-x` and `fabs` of both
(`neg32_forced`, `neg64_forced`, `fabs32_forced`, `fabs64_forced`), and the conversions
`float` to `double`, `double` to `float` and to the operand's own format
(`toDouble_forced`, `toFloat_forced`, `convertSelf_forced`; for an x87
`long double` operand that theorem only states that the result is the
operand, not which results C permits, since the C view has no conversion
relation between x87 encodings). Not covered:
complex `*` and `/`, whose parts are computed by several operations
(`LeanCFrontend.Float.Complex`), `copysign` and `conj`. x87 `long double` is in
`LeanCFrontend/Float/FreeX87.lean`. The run's report is the
conjunction of these per-operation tests: `LeanCFrontend.Interp.noteFloat_ok`
states that recording an operation leaves `IState.freeFloat` unset
exactly when it was unset and the operation's `isFree` is false.

The generic lemmas say that a permitted result that is not a NaN, of an
operation without signalling-NaN operands, is the only permitted result,
and that an exact operation's permitted result is the only one.
The interpreter's results are permitted by `lean-hardware-float`
(`X86Float.C.BinOp.eval_permitted`, `AArch64Float.C.binEval_permitted`
and their unary and conversion forms).
-/

namespace LeanCFrontend.Float

open IEEEFloat IEEEFloat.C
open LeanCFrontend.Ast (FloatBits)

/-- `isFree` false: the operation is exact, or no operand part is a
signalling NaN and no result part is a NaN. -/
theorem isFree_false {exact : Bool} {ops rs : List FloatBits} :
    FloatBits.isFree exact ops rs = false ↔
      (exact = false → (∀ o ∈ ops, o.isSNaN = false) ∧ ∀ r ∈ rs, r.isNaN = false) := by
  unfold FloatBits.isFree
  cases exact <;> simp

/-- An exact operation is never free. -/
@[simp] theorem isFree_exact (ops rs : List FloatBits) : FloatBits.isFree true ops rs = false := by
  simp [FloatBits.isFree]

theorem isNaN_of_isQNaN {f : Format} {a : Bits f} (h : a.isQNaN = true) :
    a.isNaN = true := by
  rw [IEEEFloat.Bits.isQNaN_eq] at h
  simp only [Bool.and_eq_true] at h
  exact h.1

/-! ## Generic forms -/

/-- A permitted result `e` of a binary operation with no signalling-NaN
operand and no zero tie that is not a NaN is the only permitted result. -/
theorem binOp_forced {f : Format} {op : BinOp} {a b e : Bits f}
    (he : BinOp.Permitted op a b e) (hz : op.zeroTie a b = false)
    (hs : (a.isSNaN || b.isSNaN) = false) (hn : e.isNaN = false) (r : Bits f) :
    BinOp.Permitted op a b r ↔ r = e := by
  rw [BinOp.permitted_iff_ref] at he ⊢
  simp only [hs, hz, Bool.false_eq_true, ↓reduceIte] at he ⊢
  split at he
  · rw [isNaN_of_isQNaN he] at hn; cases hn
  · subst he; simp [hn]

/-- A permitted result `e` of a unary operation on an operand that is not
a signalling NaN, that is not a NaN, is the only permitted result. -/
theorem unOp_forced {f : Format} {op : UnOp} {a e : Bits f}
    (he : UnOp.Permitted op a e) (hs : a.isSNaN = false) (hn : e.isNaN = false) (r : Bits f) :
    UnOp.Permitted op a r ↔ r = e := by
  rw [UnOp.permitted_iff_ref] at he ⊢
  simp only [hs, Bool.false_eq_true, ↓reduceIte] at he ⊢
  by_cases hx : op.isExact = true
  · simp only [hx, ↓reduceIte] at he ⊢; rw [he]
  · simp only [hx, Bool.false_eq_true, ↓reduceIte] at he ⊢
    split at he
    · rw [isNaN_of_isQNaN he] at hn; cases hn
    · subst he; simp [hn]

/-- An exact unary operation (`-x`, `fabs`) has its permitted result as the
only one, for every operand: NaN or not, signalling NaNs included. -/
theorem unOp_exact_forced {f : Format} {op : UnOp} {a e : Bits f} (hx : op.isExact = true)
    (he : UnOp.Permitted op a e) (r : Bits f) :
    UnOp.Permitted op a r ↔ r = e := by
  rw [UnOp.permitted_iff_ref] at he ⊢
  simp only [hx, ↓reduceIte] at he ⊢
  subst he; rfl

/-- A permitted result `e` of a conversion between different formats, of
an operand that is not a signalling NaN, that is not a NaN, is the only
permitted result. -/
theorem convert_forced {src dst : Format} (hne : src ≠ dst) {a : Bits src} {e : Bits dst}
    (he : ConvertPermitted src dst a e) (hs : a.isSNaN = false) (hn : e.isNaN = false)
    (r : Bits dst) : ConvertPermitted src dst a r ↔ r = e := by
  rw [convertPermitted_iff_ref] at he ⊢
  simp only [hs, hne, Bool.false_eq_true, ↓reduceIte, dite_false] at he ⊢
  split at he
  · rw [isNaN_of_isQNaN he] at hn; cases hn
  · subst he; simp [hn]

/-! ## The interpreter's operations -/

/-- The interpreter's operation for C's `op` (`+ - * /`) on the target
(`a64`: AArch64). -/
def arithBits (a64 : Bool) : BinOp → FloatBits → FloatBits → FloatBits
  | .add => FloatBits.add a64
  | .sub => FloatBits.sub a64
  | .mul => FloatBits.mul a64
  | .div => FloatBits.div a64
  | _ => fun x _ => x

/-- The arithmetic operators of C (not `fmin` and `fmax`). -/
def isArith : BinOp → Bool
  | .add | .sub | .mul | .div => true
  | _ => false

theorem zeroTie_arith {f : Format} {op : BinOp} (h : isArith op = true) (a b : Bits f) :
    op.zeroTie a b = false := by
  cases op <;> simp_all [isArith, BinOp.zeroTie]

/-- The interpreter's `double` arithmetic is `lean-hardware-float`'s
`BinOp.eval` (x86) or `binEval` at FPCR = 0 (AArch64). -/
theorem arithBits_binary64 (a64 : Bool) (op : BinOp) (h : isArith op = true) (x y : BitVec 64) :
    arithBits a64 op (.binary64 x) (.binary64 y) =
      .binary64 (if a64 then AArch64Float.C.binEval AArch64Float.Env.default Format.binary64 op x y
        else X86Float.C.BinOp.eval Format.binary64 op x y) := by
  cases op <;> simp [isArith] at h <;> cases a64 <;> rfl

/-- `arithBits_binary64` for `float`. -/
theorem arithBits_binary32 (a64 : Bool) (op : BinOp) (h : isArith op = true) (x y : BitVec 32) :
    arithBits a64 op (.binary32 x) (.binary32 y) =
      .binary32 (if a64 then AArch64Float.C.binEval AArch64Float.Env.default Format.binary32 op x y
        else X86Float.C.BinOp.eval Format.binary32 op x y) := by
  cases op <;> simp [isArith] at h <;> cases a64 <;> rfl

/-- **`+ - * /` on `double` (and a binary64 `long double`)**: when the
interpreter does not report the operation free, its result is the only
one C permits. -/
theorem arith64_forced (a64 : Bool) (op : BinOp) (hop : isArith op = true) (x y : BitVec 64)
    (h : FloatBits.isFree false [.binary64 x, .binary64 y]
      [arithBits a64 op (.binary64 x) (.binary64 y)] = false) (r : BitVec 64) :
    BinOp.Permitted (f := Format.binary64) op x y r ↔
      FloatBits.binary64 r = arithBits a64 op (.binary64 x) (.binary64 y) := by
  rw [arithBits_binary64 a64 op hop] at h ⊢
  obtain ⟨hs, hn⟩ := isFree_false.mp h rfl
  have hs' : (Bits.isSNaN (f := Format.binary64) x || Bits.isSNaN (f := Format.binary64) y)
      = false := by
    have := hs _ (List.mem_cons_self ..)
    have := hs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp_all [FloatBits.isSNaN, IEEEFloat.F64.isSNaN, IEEEFloat.F64.toBits_ofBits]
  have hn := hn _ (List.mem_singleton_self _)
  simp only [FloatBits.binary64.injEq]
  cases a64
  · exact binOp_forced (X86Float.C.BinOp.eval_permitted Format.binary64_wf op x y)
      (zeroTie_arith (f := Format.binary64) hop x y) hs'
      (by simp only [FloatBits.isNaN, IEEEFloat.F64.isNaN, Bool.false_eq_true, ↓reduceIte] at hn
          exact hn) r
  · exact binOp_forced (AArch64Float.C.binEval_permitted Format.binary64_wf _ rfl
        (AArch64Float.C.noFlush_binary64 rfl) op x y)
      (zeroTie_arith (f := Format.binary64) hop x y) hs'
      (by simp only [FloatBits.isNaN, IEEEFloat.F64.isNaN, ↓reduceIte] at hn
          exact hn) r

/-- **`+ - * /` on `float`**: as `arith64_forced`. -/
theorem arith32_forced (a64 : Bool) (op : BinOp) (hop : isArith op = true) (x y : BitVec 32)
    (h : FloatBits.isFree false [.binary32 x, .binary32 y]
      [arithBits a64 op (.binary32 x) (.binary32 y)] = false) (r : BitVec 32) :
    BinOp.Permitted (f := Format.binary32) op x y r ↔
      FloatBits.binary32 r = arithBits a64 op (.binary32 x) (.binary32 y) := by
  rw [arithBits_binary32 a64 op hop] at h ⊢
  obtain ⟨hs, hn⟩ := isFree_false.mp h rfl
  have hs' : (Bits.isSNaN (f := Format.binary32) x || Bits.isSNaN (f := Format.binary32) y)
      = false := by
    have := hs _ (List.mem_cons_self ..)
    have := hs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp_all [FloatBits.isSNaN, IEEEFloat.F32.isSNaN, IEEEFloat.F32.toBits_ofBits]
  have hn := hn _ (List.mem_singleton_self _)
  simp only [FloatBits.binary32.injEq]
  cases a64
  · exact binOp_forced (X86Float.C.BinOp.eval_permitted Format.binary32_wf op x y)
      (zeroTie_arith (f := Format.binary32) hop x y) hs'
      (by simp only [FloatBits.isNaN, IEEEFloat.F32.isNaN, Bool.false_eq_true, ↓reduceIte] at hn
          exact hn) r
  · exact binOp_forced (AArch64Float.C.binEval_permitted Format.binary32_wf _ rfl
        (AArch64Float.C.noFlush_binary32 rfl) op x y)
      (zeroTie_arith (f := Format.binary32) hop x y) hs'
      (by simp only [FloatBits.isNaN, IEEEFloat.F32.isNaN, ↓reduceIte] at hn
          exact hn) r

/-- **`sqrt` of a `double`**: as `arith64_forced`. -/
theorem sqrt64_forced (a64 : Bool) (x : BitVec 64)
    (h : FloatBits.isFree false [.binary64 x] [FloatBits.sqrt a64 (.binary64 x)] = false)
    (r : BitVec 64) :
    UnOp.Permitted (f := Format.binary64) .sqrt x r ↔
      FloatBits.binary64 r = FloatBits.sqrt a64 (.binary64 x) := by
  obtain ⟨hs, hn⟩ := isFree_false.mp h rfl
  have hs : Bits.isSNaN (f := Format.binary64) x = false := by
    simpa [FloatBits.isSNaN, IEEEFloat.F64.isSNaN, IEEEFloat.F64.toBits_ofBits] using hs _ (List.mem_singleton_self _)
  have hn := hn _ (List.mem_singleton_self _)
  cases a64
  · simp only [FloatBits.sqrt, Bool.false_eq_true, ↓reduceIte, FloatBits.binary64.injEq,
      FloatBits.isNaN] at hn ⊢
    have he : UnOp.Permitted (f := Format.binary64) .sqrt x ((X86Float.C.Double.sqrt (.ofBits x)).toBits) :=
      X86Float.C.UnOp.eval_permitted Format.binary64_wf .sqrt x
    exact unOp_forced he hs (by simpa [IEEEFloat.F64.isNaN, IEEEFloat.F64.toBits_ofBits] using hn) r
  · simp only [FloatBits.sqrt, ↓reduceIte, FloatBits.binary64.injEq, FloatBits.isNaN] at hn ⊢
    have he : UnOp.Permitted (f := Format.binary64) .sqrt x ((AArch64Float.C.Double.sqrt (.ofBits x)).toBits) :=
      AArch64Float.C.unEval_permitted Format.binary64_wf AArch64Float.Env.default rfl
        (AArch64Float.C.noFlush_binary64 rfl) .sqrt x
    exact unOp_forced he hs (by simpa [IEEEFloat.F64.isNaN, IEEEFloat.F64.toBits_ofBits] using hn) r

/-- **`-x` of a `double`**: exact, so never reported free (`isFree_exact`)
and forced for every operand, signalling NaNs included. -/
theorem neg64_forced (x r : BitVec 64) :
    UnOp.Permitted (f := Format.binary64) .neg x r ↔
      FloatBits.binary64 r = (FloatBits.binary64 x).neg := by
  simp only [FloatBits.neg, FloatBits.binary64.injEq]
  exact unOp_exact_forced rfl (X86Float.C.UnOp.eval_permitted Format.binary64_wf .neg x) r

/-- **`(float)x` of a `double`**: as `arith64_forced`. -/
theorem toFloat_forced (a64 : Bool) (x : BitVec 64)
    (h : FloatBits.isFree false [.binary64 x] [(FloatBits.binary64 x).convert a64 .binary32] = false)
    (r : BitVec 32) :
    ConvertPermitted Format.binary64 Format.binary32 x r ↔
      FloatBits.binary32 r = (FloatBits.binary64 x).convert a64 .binary32 := by
  obtain ⟨hs, hn⟩ := isFree_false.mp h rfl
  have hs : Bits.isSNaN (f := Format.binary64) x = false := by
    simpa [FloatBits.isSNaN, IEEEFloat.F64.isSNaN, IEEEFloat.F64.toBits_ofBits] using hs _ (List.mem_singleton_self _)
  have hn := hn _ (List.mem_singleton_self _)
  have hne : Format.binary64 ≠ Format.binary32 := by decide
  cases a64
  · simp only [FloatBits.convert, Bool.false_eq_true, ↓reduceIte, FloatBits.binary32.injEq,
      FloatBits.isNaN] at hn ⊢
    have he : ConvertPermitted Format.binary64 Format.binary32 x ((X86Float.C.Double.toFloat (.ofBits x)).toBits) :=
      X86Float.C.convertEval_permitted Format.binary64 Format.binary32 Format.binary32_wf hne x
    exact convert_forced hne he hs (by simpa [IEEEFloat.F32.isNaN, IEEEFloat.F32.toBits_ofBits] using hn) r
  · simp only [FloatBits.convert, ↓reduceIte, FloatBits.binary32.injEq, FloatBits.isNaN] at hn ⊢
    have he : ConvertPermitted Format.binary64 Format.binary32 x
        ((AArch64Float.C.Double.toFloat (.ofBits x)).toBits) :=
      AArch64Float.C.convertEval_permitted_of_ne_half Format.binary64_wf
        Format.binary32_wf hne (by decide) (by decide) AArch64Float.Env.default rfl rfl x
    exact convert_forced hne he hs (by simpa [IEEEFloat.F32.isNaN, IEEEFloat.F32.toBits_ofBits] using hn) r

/-- **`sqrt` of a `float`**: as `arith64_forced`. -/
theorem sqrt32_forced (a64 : Bool) (x : BitVec 32)
    (h : FloatBits.isFree false [.binary32 x] [FloatBits.sqrt a64 (.binary32 x)] = false)
    (r : BitVec 32) :
    UnOp.Permitted (f := Format.binary32) .sqrt x r ↔
      FloatBits.binary32 r = FloatBits.sqrt a64 (.binary32 x) := by
  obtain ⟨hs, hn⟩ := isFree_false.mp h rfl
  have hs : Bits.isSNaN (f := Format.binary32) x = false := by
    simpa [FloatBits.isSNaN, IEEEFloat.F32.isSNaN, IEEEFloat.F32.toBits_ofBits] using hs _ (List.mem_singleton_self _)
  have hn := hn _ (List.mem_singleton_self _)
  cases a64
  · simp only [FloatBits.sqrt, Bool.false_eq_true, ↓reduceIte, FloatBits.binary32.injEq,
      FloatBits.isNaN] at hn ⊢
    have he : UnOp.Permitted (f := Format.binary32) .sqrt x ((X86Float.C.Single.sqrt (.ofBits x)).toBits) :=
      X86Float.C.UnOp.eval_permitted Format.binary32_wf .sqrt x
    exact unOp_forced he hs (by simpa [IEEEFloat.F32.isNaN, IEEEFloat.F32.toBits_ofBits] using hn) r
  · simp only [FloatBits.sqrt, ↓reduceIte, FloatBits.binary32.injEq, FloatBits.isNaN] at hn ⊢
    have he : UnOp.Permitted (f := Format.binary32) .sqrt x ((AArch64Float.C.Single.sqrt (.ofBits x)).toBits) :=
      AArch64Float.C.unEval_permitted Format.binary32_wf AArch64Float.Env.default rfl
        (AArch64Float.C.noFlush_binary32 rfl) .sqrt x
    exact unOp_forced he hs (by simpa [IEEEFloat.F32.isNaN, IEEEFloat.F32.toBits_ofBits] using hn) r

/-- **`-x` of a `float`**: as `neg64_forced`. -/
theorem neg32_forced (x r : BitVec 32) :
    UnOp.Permitted (f := Format.binary32) .neg x r ↔
      FloatBits.binary32 r = (FloatBits.binary32 x).neg := by
  simp only [FloatBits.neg, FloatBits.binary32.injEq]
  exact unOp_exact_forced rfl (X86Float.C.UnOp.eval_permitted Format.binary32_wf .neg x) r

/-- **`fabs` of a `double`**: exact, as `neg64_forced`. -/
theorem fabs64_forced (x r : BitVec 64) :
    UnOp.Permitted (f := Format.binary64) .fabs x r ↔
      FloatBits.binary64 r = (FloatBits.binary64 x).fabs := by
  simp only [FloatBits.fabs, FloatBits.binary64.injEq]
  exact unOp_exact_forced rfl (X86Float.C.UnOp.eval_permitted Format.binary64_wf .fabs x) r

/-- **`fabs` of a `float`**: exact, as `neg64_forced`. -/
theorem fabs32_forced (x r : BitVec 32) :
    UnOp.Permitted (f := Format.binary32) .fabs x r ↔
      FloatBits.binary32 r = (FloatBits.binary32 x).fabs := by
  simp only [FloatBits.fabs, FloatBits.binary32.injEq]
  exact unOp_exact_forced rfl (X86Float.C.UnOp.eval_permitted Format.binary32_wf .fabs x) r

/-- **`(double)x` of a `float`** (exact in value, but a NaN result may have
any payload): as `arith64_forced`. -/
theorem toDouble_forced (a64 : Bool) (x : BitVec 32)
    (h : FloatBits.isFree false [.binary32 x] [(FloatBits.binary32 x).convert a64 .binary64] = false)
    (r : BitVec 64) :
    ConvertPermitted Format.binary32 Format.binary64 x r ↔
      FloatBits.binary64 r = (FloatBits.binary32 x).convert a64 .binary64 := by
  obtain ⟨hs, hn⟩ := isFree_false.mp h rfl
  have hs : Bits.isSNaN (f := Format.binary32) x = false := by
    simpa [FloatBits.isSNaN, IEEEFloat.F32.isSNaN, IEEEFloat.F32.toBits_ofBits] using hs _ (List.mem_singleton_self _)
  have hn := hn _ (List.mem_singleton_self _)
  have hne : Format.binary32 ≠ Format.binary64 := by decide
  cases a64
  · simp only [FloatBits.convert, Bool.false_eq_true, ↓reduceIte, FloatBits.binary64.injEq,
      FloatBits.isNaN] at hn ⊢
    have he : ConvertPermitted Format.binary32 Format.binary64 x ((X86Float.C.Single.toDouble (.ofBits x)).toBits) :=
      X86Float.C.convertEval_permitted Format.binary32 Format.binary64 Format.binary64_wf hne x
    exact convert_forced hne he hs (by simpa [IEEEFloat.F64.isNaN, IEEEFloat.F64.toBits_ofBits] using hn) r
  · simp only [FloatBits.convert, ↓reduceIte, FloatBits.binary64.injEq, FloatBits.isNaN] at hn ⊢
    have he : ConvertPermitted Format.binary32 Format.binary64 x
        ((AArch64Float.C.Single.toDouble (.ofBits x)).toBits) :=
      AArch64Float.C.convertEval_permitted_widen AArch64Float.Env.default rfl x
    exact convert_forced hne he hs (by simpa [IEEEFloat.F64.isNaN, IEEEFloat.F64.toBits_ofBits] using hn) r

/-- **A conversion to the operand's own format** (`(double)x` of a
`double`): exact, so never reported free (`isFree_exact`), and its result,
the operand, is forced for every operand, signalling NaNs included. For an x87 extended operand only the first part is
claimed (the result is the operand): its permitted-result clause is
`True`, the C view having no conversion relation between x87 encodings,
so the x87 case is not among the covered operations. -/
theorem convertSelf_forced (a64 : Bool) (fmt : FloatFormat) (v : FloatBits)
    (hk : v.format = fmt) :
    v.convert a64 fmt = v ∧
      match v with
      | .binary32 x => ∀ r, ConvertPermitted Format.binary32 Format.binary32 x r ↔ r = x
      | .binary64 x => ∀ r, ConvertPermitted Format.binary64 Format.binary64 x r ↔ r = x
      | .binary128 x => ∀ r, ConvertPermitted Format.binary128 Format.binary128 x r ↔ r = x
      | .x87Extended _ => True := by
  subst hk
  cases v <;> cases a64 <;>
    simp only [FloatBits.convert, FloatBits.format, and_true] <;>
    first
    | trivial
    | exact ⟨trivial, fun r => convertPermitted_self_iff _ r⟩
    | exact fun r => convertPermitted_self_iff _ r

end LeanCFrontend.Float
