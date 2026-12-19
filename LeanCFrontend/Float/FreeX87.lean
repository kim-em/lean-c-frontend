/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Float.Free

/-!
# Forced floating results: x87 extended `long double` (x86-64)

The C view of `long double` (`X86Float.C.LongDouble`) states the results C
permits on an operand's value (`XBits.operand`): any encoding of a
permitted value is permitted (a pseudo-denormal as well as the canonical
normal of the same value), and on an unsupported operand C asks nothing.
`isFree` counts an unsupported operand as a signalling NaN
(`x87.isSNaN`), so a result not reported free has operands with values;
it is then forced up to its value: a result is permitted exactly when its
value is that of the interpreter's result (`X86Float.C.LongDouble.value?`,
`none` for an unsupported encoding, which is then never permitted).

The theorems: `arith80_forced`, `sqrt80_forced` and `fma80_forced`, the
x87 forms of `arith32_forced` and `sqrt32_forced` of
`LeanCFrontend/Float/Free.lean`. Only `arith80_forced` is about operations a
checked C program reaches: no C operation computes the x87 `sqrt` (the
builtin `sqrt` is `double`'s) or `fma` (used only by complex
multiplication and division, and `long double _Complex` values are
rejected), so the other two are about the model's functions. Not
covered: conversions, `-x` and `fabs` of x87 values. -/

namespace LeanCFrontend.Float

open IEEEFloat IEEEFloat.C
open LeanCFrontend.Ast (FloatBits)

section X87
open X86Float.C.LongDouble (value? liftBin liftUn liftTri BinPermitted UnPermitted
  OnOperand OnOperand2 OnOperand3 ValueOf ValueWith)

/-! The proofs state their steps on operand values (`Option (Bits _ × Bool)`)
and rewrite with `rfl` lemmas on constructors, so that the kernel never
compares two terms that need the operand of a variable encoding reduced
(which it would try without end). -/

private theorem onOperand_some (p : Bits Format.x87 → Prop) (a : Bits Format.x87) (da : Bool) :
    OnOperand p (some (a, da)) = p a := rfl
private theorem onOperand2_some (p : Bits Format.x87 → Bits Format.x87 → Prop)
    (a b : Bits Format.x87) (da db : Bool) :
    OnOperand2 p (some (a, da)) (some (b, db)) = p a b := rfl
private theorem onOperand3_some (p : Bits Format.x87 → Bits Format.x87 → Bits Format.x87 → Prop)
    (a b c : Bits Format.x87) (da db dc : Bool) :
    OnOperand3 p (some (a, da)) (some (b, db)) (some (c, dc)) = p a b c := rfl
private theorem liftBin_some (g : Bits Format.x87 → Bits Format.x87 → Bits Format.x87)
    (a b : Bits Format.x87) (da db : Bool) :
    liftBin g (some (a, da)) (some (b, db)) = X86Float.X87.ofCanon (g a b) := rfl
private theorem liftUn_some (g : Bits Format.x87 → Bits Format.x87) (a : Bits Format.x87) (da : Bool) :
    liftUn g (some (a, da)) = X86Float.X87.ofCanon (g a) := rfl
private theorem liftTri_some (g : Bits Format.x87 → Bits Format.x87 → Bits Format.x87 → Bits Format.x87)
    (a b c : Bits Format.x87) (da db dc : Bool) :
    liftTri g (some (a, da)) (some (b, db)) (some (c, dc)) = X86Float.X87.ofCanon (g a b c) := rfl

/-- The value of a canonical encoding is itself. -/
private theorem value?_ofCanon (v : Bits Format.x87) :
    value? (.ofBits (X86Float.X87.ofCanon v)) = some v := by
  have e : value? (.ofBits (X86Float.X87.ofCanon v)) =
      Option.map Prod.fst (XBits.operand (X86Float.X87.Ext.ofBits (XBits.ofCanon v)).toBits) := rfl
  rewrite [e, X86Float.X87.Ext.toBits_ofBits, XBits.operand_ofCanon]; exact rfl

/-- A canonical encoding that `x87.isNaN` says is not a NaN has a value that
is not a NaN. -/
private theorem not_nan_ofCanon {v : Bits Format.x87}
    (h : x87.isNaN (X86Float.X87.ofCanon v) = false) : v.isNaN = false := by
  have e : x87.isNaN (X86Float.X87.ofCanon v) =
      (value? (.ofBits (X86Float.X87.ofCanon v))).all (Bits.isNaN (f := Format.x87)) := rfl
  rewrite [e, value?_ofCanon, Option.all_some] at h
  exact h

/-- `x87.isSNaN` false: the encoding has a value, which is not a signalling
NaN. -/
private theorem operand_of_isSNaN {x : X87Bits} (h : x87.isSNaN x = false) :
    ∃ a d, XBits.operand x = some (a, d) ∧ a.isSNaN = false := by
  have h' : (Option.map Prod.fst (XBits.operand (X86Float.X87.Ext.ofBits x).toBits)).all
      (Bits.isSNaN (f := Format.x87)) = false := h
  rewrite [X86Float.X87.Ext.toBits_ofBits] at h'
  generalize XBits.operand x = o at h' ⊢
  rcases o with _ | ⟨a, d⟩
  · cases h'
  · exact ⟨a, d, rfl, h'⟩

/-- The permitted results of a result `ValueWith false p r`, when `p` holds
of exactly one value `e`. -/
private theorem valueOf_iff {p : Bits Format.x87 → Prop} {e : Bits Format.x87}
    (hp : ∀ c, p c ↔ c = e) (o : Option (Bits Format.x87 × Bool)) :
    ValueOf false p o ↔ Option.map Prod.fst o = some e := by
  rcases o with _ | ⟨c, d⟩
  · simp [ValueOf]
  · simp [ValueOf, hp]

private theorem valueWith_iff {p : Bits Format.x87 → Prop} {e : Bits Format.x87}
    (hp : ∀ c, p c ↔ c = e) (r : X87Bits) : ValueWith false p (.ofBits r) ↔ value? (.ofBits r) = some e :=
  valueOf_iff hp (XBits.operand (X86Float.X87.Ext.ofBits r).toBits)

/-- `fma`'s form of `binOp_forced`. -/
private theorem fma_forced {f : Format} {a b c e : Bits f} (he : FmaPermitted a b c e)
    (hs : (a.isSNaN || b.isSNaN || c.isSNaN) = false) (hn : e.isNaN = false) (r : Bits f) :
    FmaPermitted a b c r ↔ r = e := by
  rw [fmaPermitted_iff_ref] at he ⊢
  simp only [hs, Bool.false_eq_true, ↓reduceIte] at he ⊢
  split at he
  · rw [isNaN_of_isQNaN he] at hn; cases hn
  · subst he; simp [hn]

private theorem arithBits_x87 (a64 : Bool) (op : BinOp) (hop : isArith op = true) (x y : X87Bits) :
    arithBits a64 op (.x87Extended x) (.x87Extended y) =
      .x87Extended (liftBin (X86Float.C.LongDouble.BinOp.eval87 op) (XBits.operand x) (XBits.operand y)) := by
  cases op <;> simp [isArith] at hop <;>
    (show FloatBits.x87Extended (X86Float.X87.Ext.ofBits (liftBin _
        (XBits.operand (X86Float.X87.Ext.ofBits x).toBits)
        (XBits.operand (X86Float.X87.Ext.ofBits y).toBits))).toBits = _
     rewrite [X86Float.X87.Ext.toBits_ofBits, X86Float.X87.Ext.toBits_ofBits,
       X86Float.X87.Ext.toBits_ofBits]
     exact rfl)

/-- **`+ - * /` on an x87 `long double`**: when the interpreter does not
report the operation free, a result is permitted exactly when it has the
value of the interpreter's result. -/
theorem arith80_forced (a64 : Bool) (op : BinOp) (hop : isArith op = true) (x y : X87Bits)
    (h : FloatBits.isFree false [.x87Extended x, .x87Extended y]
      [arithBits a64 op (.x87Extended x) (.x87Extended y)] = false) :
    ∃ e, arithBits a64 op (.x87Extended x) (.x87Extended y) = .x87Extended e ∧
      ∀ r : X87Bits, BinPermitted op (.ofBits x) (.ofBits y) (.ofBits r) ↔
        value? (.ofBits r) = value? (.ofBits e) := by
  obtain ⟨hs, hn⟩ := isFree_false.mp h rfl
  obtain ⟨a, da, hxa, hsa⟩ := operand_of_isSNaN (hs _ (List.mem_cons_self ..))
  obtain ⟨b, db, hyb, hsb⟩ := operand_of_isSNaN (hs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hl := arithBits_x87 a64 op hop x y
  rewrite [hxa, hyb, liftBin_some] at hl
  refine ⟨_, hl, fun r => ?_⟩
  have hn := hn _ (List.mem_singleton_self _)
  rewrite [hl] at hn
  have hvn := not_nan_ofCanon hn
  rewrite [value?_ofCanon]
  have hp : BinPermitted op (.ofBits x) (.ofBits y) (.ofBits r) = OnOperand2
      (fun a b => ValueWith (a.isSNaN || b.isSNaN) (BinOp.Permitted op a b) (.ofBits r))
      (XBits.operand (X86Float.X87.Ext.ofBits x).toBits)
      (XBits.operand (X86Float.X87.Ext.ofBits y).toBits) := rfl
  rewrite [hp, X86Float.X87.Ext.toBits_ofBits, X86Float.X87.Ext.toBits_ofBits, hxa, hyb,
    onOperand2_some, hsa, hsb]
  exact valueWith_iff (binOp_forced (X86Float.C.LongDouble.BinOp.eval87_permitted op a b)
    (zeroTie_arith hop a b) (by simp [hsa, hsb]) hvn) r

/-- **`sqrt` of an x87 `long double`**: as `arith80_forced`. -/
theorem sqrt80_forced (a64 : Bool) (x : X87Bits)
    (h : FloatBits.isFree false [.x87Extended x] [FloatBits.sqrt a64 (.x87Extended x)] = false) :
    ∃ e, FloatBits.sqrt a64 (.x87Extended x) = .x87Extended e ∧
      ∀ r : X87Bits, UnPermitted .sqrt (.ofBits x) (.ofBits r) ↔ value? (.ofBits r) = value? (.ofBits e) := by
  obtain ⟨hs, hn⟩ := isFree_false.mp h rfl
  obtain ⟨a, da, hxa, hsa⟩ := operand_of_isSNaN (hs _ (List.mem_singleton_self _))
  have hl : FloatBits.sqrt a64 (.x87Extended x) = .x87Extended (liftUn
      (fun b => (IEEEFloat.Spec.sqrt X86Float.x87Policy X86Float.X87.fmt .nearestEven b).1)
      (XBits.operand x)) := by
    show FloatBits.x87Extended (X86Float.X87.Ext.ofBits (liftUn _
      (XBits.operand (X86Float.X87.Ext.ofBits x).toBits))).toBits = _
    rewrite [X86Float.X87.Ext.toBits_ofBits, X86Float.X87.Ext.toBits_ofBits]
    exact rfl
  rewrite [hxa, liftUn_some] at hl
  refine ⟨_, hl, fun r => ?_⟩
  have hn := hn _ (List.mem_singleton_self _)
  rewrite [hl] at hn
  have hvn := not_nan_ofCanon hn
  rewrite [value?_ofCanon]
  have hp : UnPermitted .sqrt (.ofBits x) (.ofBits r) = OnOperand
      (fun a => ValueWith a.isSNaN (UnOp.Permitted .sqrt a) (.ofBits r))
      (XBits.operand (X86Float.X87.Ext.ofBits x).toBits) := rfl
  rewrite [hp, X86Float.X87.Ext.toBits_ofBits, hxa, onOperand_some, hsa]
  exact valueWith_iff (unOp_forced (X86Float.C.LongDouble.UnOp.eval87_permitted .sqrt a) hsa hvn) r

/-- **`fma` of x87 `long double`s** (one rounding): as `arith80_forced`. -/
theorem fma80_forced (a64 : Bool) (x y z : X87Bits)
    (h : FloatBits.isFree false [.x87Extended x, .x87Extended y, .x87Extended z]
      [FloatBits.fma a64 (.x87Extended x) (.x87Extended y) (.x87Extended z)] = false) :
    ∃ e, FloatBits.fma a64 (.x87Extended x) (.x87Extended y) (.x87Extended z) = .x87Extended e ∧
      ∀ r : X87Bits, X86Float.C.LongDouble.FmaPermitted (.ofBits x) (.ofBits y) (.ofBits z) (.ofBits r) ↔
        value? (.ofBits r) = value? (.ofBits e) := by
  obtain ⟨hs, hn⟩ := isFree_false.mp h rfl
  obtain ⟨a, da, hxa, hsa⟩ := operand_of_isSNaN (hs _ (List.mem_cons_self ..))
  obtain ⟨b, db, hyb, hsb⟩ := operand_of_isSNaN (hs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  obtain ⟨c, dc, hzc, hsc⟩ := operand_of_isSNaN
    (hs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  have hl : FloatBits.fma a64 (.x87Extended x) (.x87Extended y) (.x87Extended z) =
      .x87Extended (liftTri
        (fun a b c => (IEEEFloat.Spec.fma X86Float.x87Policy X86Float.X87.fmt .nearestEven a b c).1)
        (XBits.operand x) (XBits.operand y) (XBits.operand z)) := by
    show FloatBits.x87Extended (X86Float.X87.Ext.ofBits (liftTri _
      (XBits.operand (X86Float.X87.Ext.ofBits x).toBits) (XBits.operand (X86Float.X87.Ext.ofBits y).toBits)
      (XBits.operand (X86Float.X87.Ext.ofBits z).toBits))).toBits = _
    rewrite [X86Float.X87.Ext.toBits_ofBits, X86Float.X87.Ext.toBits_ofBits,
      X86Float.X87.Ext.toBits_ofBits, X86Float.X87.Ext.toBits_ofBits]
    exact rfl
  rewrite [hxa, hyb, hzc, liftTri_some] at hl
  refine ⟨_, hl, fun r => ?_⟩
  have hn := hn _ (List.mem_singleton_self _)
  rewrite [hl] at hn
  have hvn := not_nan_ofCanon hn
  rewrite [value?_ofCanon]
  have hp : X86Float.C.LongDouble.FmaPermitted (.ofBits x) (.ofBits y) (.ofBits z) (.ofBits r) =
      OnOperand3
        (fun a b c => ValueWith (a.isSNaN || b.isSNaN || c.isSNaN) (FmaPermitted a b c) (.ofBits r))
        (XBits.operand (X86Float.X87.Ext.ofBits x).toBits) (XBits.operand (X86Float.X87.Ext.ofBits y).toBits)
        (XBits.operand (X86Float.X87.Ext.ofBits z).toBits) := rfl
  rewrite [hp, X86Float.X87.Ext.toBits_ofBits, X86Float.X87.Ext.toBits_ofBits,
    X86Float.X87.Ext.toBits_ofBits, hxa, hyb, hzc, onOperand3_some, hsa, hsb, hsc]
  exact valueWith_iff (fma_forced (X86Float.C.LongDouble.fma87_permitted a b c)
    (by simp [hsa, hsb, hsc]) hvn) r

end X87

end LeanCFrontend.Float
