/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Check.EraseEnums.Ice

/-!
# Erasing enumerated types: the local conditions of expression nodes (issue #374)

Each local condition of `ExprWT` (`Common`, `ConvOK`, `ArithOK`, ...) that
holds of a node in an environment holds of the node's erasure in the
erased environment (`Env.eraseEnums`).
-/

set_option linter.unusedSimpArgs false

namespace LeanCFrontend.Check
open LeanCFrontend.Ast

section
variable (Γ : Env)

theorem bitFieldOf?_eraseEnums (l : Expr) :
    bitFieldOf? Γ.eraseEnums (l.eraseEnums Γ.prog.enums) =
      (bitFieldOf? Γ l).map (Member.eraseEnums Γ.prog.enums) := by
  rcases l with ⟨n, T, c, loc⟩
  cases n
  case bitField x ci i =>
    simp only [bitFieldOf?, Expr.eraseEnums_mk, ExprNode.eraseEnums_bitField, Env.eraseEnums_prog, memberOf_pe]
    cases h : memberOf Γ.prog ci i with
    | none => simp [h]
    | some Cm => rcases Cm with ⟨C, m⟩; simp [h]; try (split <;> simp_all)
  all_goals simp [bitFieldOf?]

theorem bitFieldRead?_eraseEnums (x : Expr) :
    bitFieldRead? Γ.eraseEnums (x.eraseEnums Γ.prog.enums) =
      (bitFieldRead? Γ x).map (Member.eraseEnums Γ.prog.enums) := by
  rcases x with ⟨n, T, c, loc⟩
  rw [bitFieldRead?, bitFieldRead?]
  cases n
  case conv k y fc fe => cases k <;> simp [bitFieldOf?_eraseEnums]
  case bitField y ci i =>
    have := bitFieldOf?_eraseEnums Γ (.mk (.bitField y ci i) T c loc)
    simp only [Expr.eraseEnums_mk, ExprNode.eraseEnums_bitField] at this
    cases c <;> simp [this]
  case comma a b => simp only [Expr.eraseEnums_mk, ExprNode.eraseEnums_comma]; exact bitFieldRead?_eraseEnums b
  case stmtExpr locals body v =>
    rcases v with _ | v
    · simp
    · simp only [Expr.eraseEnums_mk, ExprNode.eraseEnums_stmtExpr, Option.map_some]
      exact bitFieldRead?_eraseEnums v
  all_goals simp [bitFieldOf?_eraseEnums]
termination_by sizeOf x
decreasing_by all_goals simp_wf; omega

theorem bitFieldPromotion?_eraseEnums (m : Member) :
    bitFieldPromotion? Γ.eraseEnums (m.eraseEnums Γ.prog.enums) = bitFieldPromotion? Γ m := by
  simp only [bitFieldPromotion?, Member.eraseEnums_bitField, Member.eraseEnums_type, QualType.eraseEnums_ty,
    Env.eraseEnums_prog, Env.eraseEnums_target, intKindOf_pe, intKindOf_eraseEnums]
  rfl

theorem bitFieldOperandTy?_eraseEnums (l : Expr) :
    bitFieldOperandTy? Γ.eraseEnums (l.eraseEnums Γ.prog.enums) = bitFieldOperandTy? Γ l := by
  simp only [bitFieldOperandTy?, bitFieldOf?_eraseEnums]
  cases bitFieldOf? Γ l <;> simp [bitFieldPromotion?_eraseEnums]

theorem promotedLvalueTy?_eraseEnums (l : Expr) :
    promotedLvalueTy? Γ.eraseEnums (l.eraseEnums Γ.prog.enums) = promotedLvalueTy? Γ l := by
  simp only [promotedLvalueTy?, bitFieldOperandTy?_eraseEnums, Expr.eraseEnums_ty, QualType.eraseEnums_ty,
    Env.eraseEnums_prog, Env.eraseEnums_target, intKindOf_pe, intKindOf_eraseEnums]

theorem fetchComputeTy?_eraseEnums (A : CType) :
    fetchComputeTy? Γ.eraseEnums (A.eraseEnums Γ.prog.enums) = fetchComputeTy? Γ A := by
  simp [fetchComputeTy?, intKindOf_pe]

theorem NoPendingPromotion.eraseEnums {x : Expr} (h : NoPendingPromotion Γ x) :
    NoPendingPromotion Γ.eraseEnums (x.eraseEnums Γ.prog.enums) := by
  unfold NoPendingPromotion at h ⊢
  rw [bitFieldRead?_eraseEnums]
  cases hb : bitFieldRead? Γ x with
  | none => simp
  | some m =>
    simp only [hb] at h
    simp only [Option.map_some, bitFieldPromotion?_eraseEnums]
    cases hp : bitFieldPromotion? Γ m with
    | none => simp
    | some k => simp only [hp] at h; simp [h]

theorem ConvPairOK.eraseEnums {k : ConvKind} {a b : CType} (h : ConvPairOK Γ k a b) :
    ConvPairOK Γ.eraseEnums k (a.eraseEnums Γ.prog.enums) (b.eraseEnums Γ.prog.enums) := by
  unfold ConvPairOK at h ⊢
  cases k <;> simp only at h ⊢
  case intPromotion =>
    simp only [Env.eraseEnums_prog, Env.eraseEnums_target, intKindOf_pe, intKindOf_eraseEnums]
    split at h
    · subst h; rfl
    · exact h.elim
  case usualArith =>
    simp only [Env.eraseEnums_prog, Env.eraseEnums_target, isArithTy_pe, isArithTy_eraseEnums,
      isComplexTy_eraseEnums, commonReal_pe, corrReal_eraseEnums]
    exact ⟨h.1, h.2.1, h.2.2.1, commonReal_eraseEnums_some h.2.2.2⟩
  case assign => simpa [isArithTy_pe] using h
  case cast =>
    simp only [Env.eraseEnums_prog, Env.eraseEnums_target, isArithTy_pe, isArithTy_eraseEnums,
      isPointerTy_eraseEnums, isCompositeTy_eraseEnums, CType.erase_eraseEnums]
    rcases h with h | ⟨h1, h2⟩
    · exact .inl h
    · exact .inr ⟨by rw [h1], h2⟩
  case toBool =>
    simp only [Env.eraseEnums_prog, Env.eraseEnums_target, isScalarTy_pe, isScalarTy_eraseEnums]
    exact ⟨h.1, by rw [h.2]; rfl⟩
  all_goals exact h

theorem IntPromotionOK.eraseEnums {x : Expr} {T : CType} (h : IntPromotionOK Γ x T) :
    IntPromotionOK Γ.eraseEnums (x.eraseEnums Γ.prog.enums) (T.eraseEnums Γ.prog.enums) := by
  unfold IntPromotionOK at h ⊢
  rw [bitFieldRead?_eraseEnums]
  cases hb : bitFieldRead? Γ x with
  | none =>
    simp only [hb, Option.bind_none] at h
    simpa using ConvPairOK.eraseEnums Γ h
  | some m =>
    simp only [hb, Option.bind_some] at h
    simp only [Option.map_some, Option.bind_some, bitFieldPromotion?_eraseEnums]
    split at h
    · subst h; rfl
    · simpa using ConvPairOK.eraseEnums Γ h

end

/-- The rewrites that move erasure through the functions `WellTyped` applies
to types and to the program. -/
macro "ee_simp" : tactic => `(tactic| simp only [Env.eraseEnums_target, Env.eraseEnums_prog,
  Env.eraseEnums_vars, Env.eraseEnums_ret, Env.eraseEnums_scope, Env.eraseEnums_variadic,
  Env.eraseEnums_inlineOnly, Env.eraseEnums_labels, Env.eraseEnums_vmLive, Env.eraseEnums_blockLive,
  Env.eraseEnums_blockLocals, Env.eraseEnums_breakLive, Env.eraseEnums_continueLive, Env.eraseEnums_frees,
  Env.eraseEnums_canBreak, Env.eraseEnums_canContinue, Env.eraseEnums_switchKind, Env.eraseEnums_fnSymbol,
  Env.eraseEnums_fnLabels,
  Expr.eraseEnums_ty, Expr.eraseEnums_cat, QualType.eraseEnums_ty, QualType.eraseEnums_quals,
  intKindOf_pe, isIntegerTy_pe, isRealTy_pe, isArithTy_pe, isScalarTy_pe, arithKindOf_pe, commonReal_pe,
  defaultPromote_pe, alignOfTy_pe, sizeOfTy_pe, isCompleteObj_pe, sizeofValue_pe, alignofValue_pe,
  ptrElemSize_pe, tyOK_pe, qtyOK_pe, isDefaultPromoted_pe, atomicTyOK_pe,
  intKindOf_eraseEnums, isIntegerTy_eraseEnums, isRealTy_eraseEnums, isArithTy_eraseEnums,
  isScalarTy_eraseEnums, arithKindOf_eraseEnums, alignOfTy_eraseEnums, sizeOfTy_eraseEnums,
  isCompleteObj_eraseEnums, sizeofValue_eraseEnums, alignofValue_eraseEnums, ptrElemSize_eraseEnums,
  isPointerTy_eraseEnums, isArrayTy_eraseEnums, isFunctionTy_eraseEnums, isCompositeTy_eraseEnums,
  isComplexTy_eraseEnums, CType.isAtomic_eraseEnums, CType.nonAtomic_eraseEnums, typeBounds_eraseEnums,
  isVLATy_eraseEnums, isVMTy_eraseEnums, isAtomicBase_eraseEnums, corrReal_eraseEnums, atomicBase_eraseEnums,
  CType.erase_eraseEnums, QualType.erase_eraseEnums,
  CType.eraseEnums_eq_void, CType.eraseEnums_eq_float, CType.eraseEnums_eq_complex,
  CType.eraseEnums_eq_nullptr, CType.eraseEnums_eq_composite, CType.eraseEnums_eq_ptrVoid,
  isRealToComplexUsual_eraseEnums, isBitFieldB_eraseEnums, isIntConstB_eraseEnums,
  subscriptOperandB_eraseEnums, isTransparentArg_eraseEnums, isVaArgPack_eraseEnums,
  isRegVarExpr_eraseEnums, bitFieldOperandTy?_eraseEnums, promotedLvalueTy?_eraseEnums,
  fetchComputeTy?_eraseEnums, iceVal_eraseEnums, isNullPtrConst_eraseEnums] at *)

section
variable (Γ : Env)

theorem Common.eraseEnums (H : EnumsErasable Γ.prog) {T : QualType} {cat : ValueCat} (h : Common Γ T cat) :
    Common Γ.eraseEnums (T.eraseEnums Γ.prog.enums) cat := by
  unfold Common at h ⊢
  ee_simp
  simpa [tyOK_eraseEnums H] using h

theorem IntConstOK.eraseEnums {v : Int} {T : QualType} {cat : ValueCat} (h : IntConstOK Γ v T cat) :
    IntConstOK Γ.eraseEnums v (T.eraseEnums Γ.prog.enums) cat := by
  unfold IntConstOK at h ⊢
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  ee_simp
  rcases T with ⟨Tt, q, w⟩
  cases Tt
  case enum id =>
    rcases CType.eraseEnums_enum_cases (es := Γ.prog.enums) id with ⟨_, h⟩ | ⟨e, he, _, h⟩
    · simp only [QualType.mk_ty, h] at h2 ⊢; exact h2
    · simp only [QualType.mk_ty, h] at h2 ⊢
      simpa [intKindOf, he] using h2
  all_goals exact h2

theorem FloatConstOK.eraseEnums {v : FloatBits} {T : QualType} {cat : ValueCat} (h : FloatConstOK Γ v T cat) :
    FloatConstOK Γ.eraseEnums v (T.eraseEnums Γ.prog.enums) cat := by
  unfold FloatConstOK at h ⊢
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rcases T with ⟨Tt, q, w⟩
  cases Tt
  case float k => exact h2
  case enum id =>
    rcases CType.eraseEnums_enum_cases (es := Γ.prog.enums) id with ⟨_, h⟩ | ⟨e, he, _, h⟩ <;>
      simp only [QualType.mk_ty, h, QualType.eraseEnums_mk] at h2 ⊢ <;> exact h2
  all_goals exact h2

theorem ComplexConstOK.eraseEnums {re im : FloatBits} {T : QualType} {cat : ValueCat}
    (h : ComplexConstOK re im T cat) : ComplexConstOK re im (T.eraseEnums es) cat := by
  unfold ComplexConstOK at h ⊢
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rcases T with ⟨Tt, q, w⟩
  cases Tt
  case complex k => exact h2
  case enum id =>
    rcases CType.eraseEnums_enum_cases (es := es) id with ⟨_, h⟩ | ⟨e, he, _, h⟩ <;>
      simp only [QualType.mk_ty, h, QualType.eraseEnums_mk] at h2 ⊢ <;> exact h2
  all_goals exact h2

theorem StringTypeOK.eraseEnums {sd : StringData} {T : QualType} (h : StringTypeOK sd T) :
    StringTypeOK sd (T.eraseEnums es) := by
  unfold StringTypeOK stringType at h ⊢
  rw [QualType.erase_eraseEnums]
  rcases h with h | h <;> rw [h] <;> simp [QualType.erase, CType.erase]

theorem CastFlagOK.eraseEnums {k : ConvKind} {fc : Bool} {x : Expr} {T : QualType} (h : CastFlagOK Γ k fc x T) :
    CastFlagOK Γ.eraseEnums k fc (x.eraseEnums Γ.prog.enums) (T.eraseEnums Γ.prog.enums) := by
  unfold CastFlagOK at h ⊢
  ee_simp
  exact h

theorem ConvOK.eraseEnums {k : ConvKind} {x : Expr} {T : QualType} (h : ConvOK Γ k x T) :
    ConvOK Γ.eraseEnums k (x.eraseEnums Γ.prog.enums) (T.eraseEnums Γ.prog.enums) := by
  unfold ConvOK at h ⊢
  obtain ⟨hq, h⟩ := h
  refine ⟨by simp [hq], ?_⟩
  cases k <;> simp only at h ⊢
  case lvalue =>
    ee_simp
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h1, h2, by rw [h3], by simpa using h4⟩
  case arrayDecay =>
    ee_simp
    generalize x.ty.ty = X at h ⊢
    cases X
    case array e n => simp only [CType.eraseEnums_array] at h ⊢; rw [h, ← CType.erase_eraseEnums]; rfl
    case enum id =>
      rcases CType.eraseEnums_enum_cases (es := Γ.prog.enums) id with ⟨_, h'⟩ | ⟨_, _, _, h'⟩ <;>
        simp only [h'] <;> exact h
    all_goals exact h
  case functionDecay =>
    ee_simp
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    generalize x.ty.ty = X at h2 ⊢
    cases X
    case function f => simp only [CType.eraseEnums_function] at h2 ⊢; rw [h2, ← CType.erase_eraseEnums]; rfl
    case enum id =>
      rcases CType.eraseEnums_enum_cases (es := Γ.prog.enums) id with ⟨_, h'⟩ | ⟨_, _, _, h'⟩ <;>
        simp only [h'] <;> exact h2
    all_goals exact h2
  case intPromotion =>
    exact ⟨by simpa using h.1, by simpa using IntPromotionOK.eraseEnums Γ h.2⟩
  case usualArith | assign | cast | toBool =>
    exact ⟨by simpa using h.1, by simpa using ConvPairOK.eraseEnums Γ h.2⟩
  case nullToPointer =>
    ee_simp
    exact h
  case defaultArgPromotion =>
    ee_simp
    obtain ⟨h1, h2⟩ := h
    refine ⟨h1, ?_⟩
    rcases h2 with ⟨ha, hb⟩ | h2 | h2
    · exact .inl ⟨by simp [ha], by simp [hb]⟩
    · exact .inr (.inl (by simpa using IntPromotionOK.eraseEnums Γ h2))
    · refine .inr (.inr ?_)
      generalize x.ty.ty = X at h2 ⊢
      cases X
      case int k => cases k <;> simp only [CType.eraseEnums_int] at h2 ⊢ <;> first | exact h2.elim | rw [h2]; rfl
      all_goals exact h2.elim
  all_goals (ee_simp; exact h)

end

@[simp] theorem isComplexOperand_eraseEnums (fk : FloatKind) (ty : CType) :
    isComplexOperand fk (ty.eraseEnums es) = isComplexOperand fk ty := by
  simp [isComplexOperand]

theorem bodyLabels_eraseEnums (b : FunctionBody) : bodyLabels (b.eraseEnums es) = bodyLabels b := by
  simp [bodyLabels, FunctionBody.eraseEnums]
  exact congrArg (List.map Prod.fst) (labelsOf_eraseEnums [] [b.body])

theorem funHasLabel_pe (p : Program) (f l : String) (name : Option String) :
    funHasLabel p.eraseEnums f l name = funHasLabel p f l name := by
  simp only [funHasLabel, Program.eraseEnums_functions, Program.eraseEnums_sharedFunctions, Array.toList_map,
    ← List.map_append, List.any_map]
  congr 1; funext fd
  cases hb : fd.body <;> simp [FunctionDecl.eraseEnums, hb, bodyLabels_eraseEnums]

/-- The pointer types among the erasures: erasures of pointer types. -/
theorem CType.eraseEnums_pointer_cases {es : Array EnumInfo} {X : CType} {q : QualType}
    (h : X.eraseEnums es = .pointer q) : ∃ q', X = .pointer q' ∧ q = q'.eraseEnums es := by
  obtain ⟨q', rfl, rfl⟩ := CType.eraseEnums_eq_pointer.1 h; exact ⟨q', rfl, rfl⟩

/-- Closes a local condition of an erased node from the node's own, once
`ee_simp` has moved the erasure. -/
macro "ee_close" : tactic => `(tactic| (repeat' split) <;> simp_all [isComplexOperand_eraseEnums, NoPendingPromotion.eraseEnums, isPromotedArith_eraseEnums,
  PointeesCompatible.eraseEnums, vlaSizeB_eraseEnums, memberOf_pe, qualifyT_eraseEnums, funHasLabel_pe, CType.erase, QualType.erase])

section
variable (Γ : Env)

theorem UnaryOK.eraseEnums {op : UnaryArith} {k : ArithKind} {x : Expr} {T : QualType} {cat : ValueCat} (h : UnaryOK Γ op k x T cat) :
    UnaryOK Γ.eraseEnums op k (x.eraseEnums Γ.prog.enums) (T.eraseEnums Γ.prog.enums) cat := by
  unfold UnaryOK at h ⊢
  ee_simp
  ee_close

theorem LogNotOK.eraseEnums {x : Expr} {T : QualType} {cat : ValueCat} (h : LogNotOK Γ x T cat) :
    LogNotOK Γ.eraseEnums (x.eraseEnums Γ.prog.enums) (T.eraseEnums Γ.prog.enums) cat := by
  unfold LogNotOK at h ⊢
  ee_simp
  ee_close

theorem ArithOK.eraseEnums {op : ArithOp} {k : ArithKind} {l r : Expr} {T : QualType} {cat : ValueCat} (h : ArithOK Γ op k l r T cat) :
    ArithOK Γ.eraseEnums op k (l.eraseEnums Γ.prog.enums) (r.eraseEnums Γ.prog.enums) (T.eraseEnums Γ.prog.enums) cat := by
  unfold ArithOK at h ⊢
  ee_simp
  ee_close

theorem CmpOK.eraseEnums {op : CmpOp} {k : CmpKind} {l r : Expr} {T : QualType} {cat : ValueCat} (h : CmpOK Γ op k l r T cat) :
    CmpOK Γ.eraseEnums op k (l.eraseEnums Γ.prog.enums) (r.eraseEnums Γ.prog.enums) (T.eraseEnums Γ.prog.enums) cat := by
  unfold CmpOK at h ⊢
  ee_simp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, h2, h3, by simp [h4], NoPendingPromotion.eraseEnums Γ h5, NoPendingPromotion.eraseEnums Γ h6,
    by rw [h7], ?_⟩
  by_cases hk : k = .pointer
  · simp only [hk, ↓reduceIte] at h8 ⊢
    refine ⟨h8.1, fun hr => ?_⟩
    have h9 := h8.2 hr
    generalize l.ty.ty = L at h9 ⊢
    cases L
    case pointer q => simpa using h9
    case enum id =>
      rcases CType.eraseEnums_enum_cases (es := Γ.prog.enums) id with ⟨_, h'⟩ | ⟨_, _, _, h'⟩ <;>
        simp only [h'] <;> exact h9
    all_goals exact h9
  · simp only [hk, ↓reduceIte] at h8 ⊢
    split at h8
    · exact ⟨h8.1, by simp [h8.2]⟩
    · exact ⟨isPromotedArith_eraseEnums (p := Γ.prog) h8.1, h8.2⟩

theorem PtrAddOK.eraseEnums {ptr idx : Expr} {sz : Nat} {T : QualType} {cat : ValueCat} (h : PtrAddOK Γ ptr idx sz T cat) :
    PtrAddOK Γ.eraseEnums (ptr.eraseEnums Γ.prog.enums) (idx.eraseEnums Γ.prog.enums) sz (T.eraseEnums Γ.prog.enums) cat := by
  unfold PtrAddOK at h ⊢
  ee_simp
  ee_close

theorem VMPtrAddOK.eraseEnums {ptr idx sz : Expr} {T : QualType} {cat : ValueCat} (h : VMPtrAddOK Γ ptr idx sz T cat) :
    VMPtrAddOK Γ.eraseEnums (ptr.eraseEnums Γ.prog.enums) (idx.eraseEnums Γ.prog.enums) (sz.eraseEnums Γ.prog.enums) (T.eraseEnums Γ.prog.enums) cat := by
  unfold VMPtrAddOK at h ⊢
  ee_simp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, q, hq, h9⟩ := h
  exact ⟨h1, h2, h3, NoPendingPromotion.eraseEnums Γ h4, h5, by rw [h6], h7,
    isPromotedArith_eraseEnums (p := Γ.prog) h8, q.eraseEnums Γ.prog.enums, by simp [hq],
    by simpa using vlaSizeB_eraseEnums Γ.target Γ.prog _ _ h9⟩

theorem SizedPointee.eraseEnums {ty : CType} (h : SizedPointee Γ ty) :
    SizedPointee Γ.eraseEnums (ty.eraseEnums Γ.prog.enums) := by
  unfold SizedPointee at h ⊢
  obtain ⟨q, rfl, h⟩ := h
  exact ⟨q.eraseEnums Γ.prog.enums, rfl, by ee_simp; exact h⟩

theorem VMPtrDiffOK.eraseEnums {l r sz : Expr} {T : QualType} {cat : ValueCat} (h : VMPtrDiffOK Γ l r sz T cat) :
    VMPtrDiffOK Γ.eraseEnums (l.eraseEnums Γ.prog.enums) (r.eraseEnums Γ.prog.enums) (sz.eraseEnums Γ.prog.enums) (T.eraseEnums Γ.prog.enums) cat := by
  unfold VMPtrDiffOK at h ⊢
  ee_simp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, q, hq, h9⟩ := h
  refine ⟨h1, h2, h3, by simp [h4], SizedPointee.eraseEnums Γ h5, SizedPointee.eraseEnums Γ h6,
    by simpa using PointeesCompatible.eraseEnums h7, q.eraseEnums Γ.prog.enums, ?_,
    by simpa using vlaSizeB_eraseEnums Γ.target Γ.prog _ _ h9⟩
  rcases hq with hq | hq <;> simp [hq]

theorem BoundSizeOK.eraseEnums {e : Expr} (h : BoundSizeOK Γ e) :
    BoundSizeOK Γ.eraseEnums (e.eraseEnums Γ.prog.enums) := by
  unfold BoundSizeOK at h ⊢
  ee_simp
  ee_close

theorem PtrDiffOK.eraseEnums {l r : Expr} {sz : Nat} {T : QualType} {cat : ValueCat} (h : PtrDiffOK Γ l r sz T cat) :
    PtrDiffOK Γ.eraseEnums (l.eraseEnums Γ.prog.enums) (r.eraseEnums Γ.prog.enums) sz (T.eraseEnums Γ.prog.enums) cat := by
  unfold PtrDiffOK at h ⊢
  ee_simp
  ee_close

theorem LogicOK.eraseEnums {l r : Expr} {T : QualType} {cat : ValueCat} (h : LogicOK Γ l r T cat) :
    LogicOK Γ.eraseEnums (l.eraseEnums Γ.prog.enums) (r.eraseEnums Γ.prog.enums) (T.eraseEnums Γ.prog.enums) cat := by
  unfold LogicOK at h ⊢
  ee_simp
  ee_close

theorem CondOK.eraseEnums {c a b : Expr} {T : QualType} {cat : ValueCat} (h : CondOK Γ c a b T cat) :
    CondOK Γ.eraseEnums (c.eraseEnums Γ.prog.enums) (a.eraseEnums Γ.prog.enums) (b.eraseEnums Γ.prog.enums) (T.eraseEnums Γ.prog.enums) cat := by
  unfold CondOK at h ⊢
  ee_simp
  ee_close

theorem CommaOK.eraseEnums {l r : Expr} {T : QualType} {cat : ValueCat} (h : CommaOK l r T cat) :
    CommaOK (l.eraseEnums Γ.prog.enums) (r.eraseEnums Γ.prog.enums) (T.eraseEnums Γ.prog.enums) cat := by
  unfold CommaOK at h ⊢
  ee_simp
  ee_close

theorem DerefOK.eraseEnums {x : Expr} {sub : Bool} {T : QualType} {cat : ValueCat} (h : DerefOK x sub T cat) :
    DerefOK (x.eraseEnums Γ.prog.enums) sub (T.eraseEnums Γ.prog.enums) cat := by
  unfold DerefOK at h ⊢
  ee_simp
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  generalize x.ty.ty = X at h4 ⊢
  cases X
  case pointer q => simp only [CType.eraseEnums_pointer]; rw [h4, QualType.erase_eraseEnums]
  case enum id =>
    rcases CType.eraseEnums_enum_cases (es := Γ.prog.enums) id with ⟨_, h'⟩ | ⟨_, _, _, h'⟩ <;>
      simp only [h'] <;> exact h4
  all_goals exact h4

theorem AddrOfOK.eraseEnums {x : Expr} {T : QualType} {cat : ValueCat} (h : AddrOfOK x T cat) :
    AddrOfOK (x.eraseEnums Γ.prog.enums) (T.eraseEnums Γ.prog.enums) cat := by
  unfold AddrOfOK at h ⊢
  ee_simp
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [h5, ← CType.erase_eraseEnums]; rfl

theorem LabelAddrOK.eraseEnums {f l : String} {T : QualType} {cat : ValueCat} (h : LabelAddrOK Γ f l T cat) :
    LabelAddrOK Γ.eraseEnums f l (T.eraseEnums Γ.prog.enums) cat := by
  unfold LabelAddrOK at h ⊢
  ee_simp
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  revert h4
  cases Γ.fnSymbol with
  | some s => exact id
  | none => simp [funHasLabel_pe]

theorem ComputedGotoOK.eraseEnums {e : Expr} (h : ComputedGotoOK Γ e) :
    ComputedGotoOK Γ.eraseEnums (e.eraseEnums Γ.prog.enums) := by
  unfold ComputedGotoOK at h ⊢
  ee_simp
  exact h

theorem MemberOK.eraseEnums {bit : Bool} {x : Expr} {c : CompositeId} {i : Nat} {T : QualType} {cat : ValueCat} (h : MemberOK Γ bit x c i T cat) :
    MemberOK Γ.eraseEnums bit (x.eraseEnums Γ.prog.enums) c i (T.eraseEnums Γ.prog.enums) cat := by
  unfold MemberOK at h ⊢
  ee_simp
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, by simp [h2], ?_⟩
  rw [memberOf_pe]
  cases hm : memberOf Γ.prog c i with
  | none => simp [hm] at h3
  | some Cm =>
    rcases Cm with ⟨C, m⟩
    simp only [hm] at h3
    obtain ⟨h4, h5, h6, h7⟩ := h3
    simp only [Option.map_some, Composite.eraseEnums_complete, Member.eraseEnums_bitField,
      Member.designates_eraseEnums, Member.eraseEnums_type]
    refine ⟨h4, h5, h6, ?_⟩
    rw [h7, ← QualType.erase_eraseEnums, qualifyT_eraseEnums]

theorem ComplexPartOK.eraseEnums {x : Expr} {T : QualType} {cat : ValueCat} (h : ComplexPartOK x T cat) :
    ComplexPartOK (x.eraseEnums Γ.prog.enums) (T.eraseEnums Γ.prog.enums) cat := by
  unfold ComplexPartOK at h ⊢
  ee_simp
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  generalize x.ty.ty = X at h2 ⊢
  cases X
  case complex k => simp only [CType.eraseEnums_complex]; rw [h2]; rfl
  case enum id =>
    rcases CType.eraseEnums_enum_cases (es := Γ.prog.enums) id with ⟨_, h'⟩ | ⟨_, _, _, h'⟩ <;>
      simp only [h'] <;> exact h2
  all_goals exact h2

theorem LvalueShapeOK.eraseEnums {l : Expr} (h : LvalueShapeOK Γ l) :
    LvalueShapeOK Γ.eraseEnums (l.eraseEnums Γ.prog.enums) := by
  unfold LvalueShapeOK at h ⊢
  ee_simp
  ee_close

theorem AssignOK.eraseEnums {l r : Expr} {T : QualType} {cat : ValueCat} (h : AssignOK Γ l r T cat) :
    AssignOK Γ.eraseEnums (l.eraseEnums Γ.prog.enums) (r.eraseEnums Γ.prog.enums) (T.eraseEnums Γ.prog.enums) cat := by
  unfold AssignOK at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, LvalueShapeOK.eraseEnums Γ h2, by simpa using h3, ?_, by simpa using h5, ?_⟩ <;> ee_simp
  · rw [h4]
  · rw [h6]

end

/-- `ee_close` with the conditions of this section. -/
macro "ee_close'" : tactic => `(tactic| (repeat' split) <;> simp_all [isComplexOperand_eraseEnums,
  NoPendingPromotion.eraseEnums, isPromotedArith_eraseEnums, PointeesCompatible.eraseEnums, vlaSizeB_eraseEnums,
  memberOf_pe, qualifyT_eraseEnums, funHasLabel_pe, CType.erase, QualType.erase, LvalueShapeOK.eraseEnums,
  ConvPairOK.eraseEnums])

section
variable (Γ : Env)

/-- Under `EnumsErasable`, `_Bool` is the erasure of `_Bool` only. -/
theorem CType.eraseEnums_eq_bool (H : EnumsErasable Γ.prog) {ty : CType} :
    ty.eraseEnums Γ.prog.enums = .int .bool ↔ ty = .int .bool := by
  rw [CType.eraseEnums_eq_int]
  constructor
  · rintro (h | ⟨id, rfl, h⟩)
    · exact h
    · obtain ⟨e, he, hc, h2⟩ := enumCompat?_eq_some.1 h
      exact absurd h2 (H.compat he hc).2
  · exact .inl

theorem IntPtrFromOK.eraseEnums (H : EnumsErasable Γ.prog) {fromC : ConvKind} {A : CType}
    (h : IntPtrFromOK fromC A) : IntPtrFromOK fromC (A.eraseEnums Γ.prog.enums) := by
  unfold IntPtrFromOK at h ⊢
  rw [CType.erase_eraseEnums]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, by rw [h2]; rfl⟩
  · exact .inr ⟨h1, fun h3 => h2 ((CType.eraseEnums_eq_bool Γ H).1 h3)⟩

theorem bitFieldOperandTy?_int {l : Expr} {bt : CType} (h : bitFieldOperandTy? Γ l = some bt) :
    ∃ k, bt = .int k := by
  simp only [bitFieldOperandTy?, Option.map_eq_some_iff] at h
  obtain ⟨k, _, rfl⟩ := h
  exact ⟨k, rfl⟩

theorem fetchComputeTy?_int {A c : CType} (h : fetchComputeTy? Γ A = some c) :
    c.eraseEnums Γ.prog.enums = c := by
  simp only [fetchComputeTy?, Option.map_eq_some_iff] at h
  obtain ⟨k, _, rfl⟩ := h
  rfl

theorem promotedLvalueTy?_int {l : Expr} {c : CType} (h : promotedLvalueTy? Γ l = some c) :
    c.eraseEnums Γ.prog.enums = c := by
  unfold promotedLvalueTy? at h
  split at h
  · rename_i bt hb
    cases h
    obtain ⟨k, rfl⟩ := bitFieldOperandTy?_int Γ hb
    rfl
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨k, _, rfl⟩ := h
    rfl

theorem bitFieldConv_eraseEnums {l : Expr} {toC : ConvKind} {ct : CType}
    (h : match bitFieldOperandTy? Γ l with
      | some bt => ConvPairOK Γ toC bt ct
      | none => False) :
    match bitFieldOperandTy? Γ.eraseEnums (l.eraseEnums Γ.prog.enums) with
    | some bt => ConvPairOK Γ.eraseEnums toC bt (ct.eraseEnums Γ.prog.enums)
    | none => False := by
  rw [bitFieldOperandTy?_eraseEnums]
  split at h
  · rename_i bt hb
    obtain ⟨k, rfl⟩ := bitFieldOperandTy?_int Γ hb
    try simp only [hb]
    simpa using ConvPairOK.eraseEnums Γ h
  · exact h.elim

theorem CompoundAssignOK.eraseEnums {op : ArithOp} {k : ArithKind} {l r : Expr} {ct : QualType}
    {toC fromC : ConvKind} {T : QualType} {cat : ValueCat} (h : CompoundAssignOK Γ op k l r ct toC fromC T cat) :
    CompoundAssignOK Γ.eraseEnums op k (l.eraseEnums Γ.prog.enums) (r.eraseEnums Γ.prog.enums)
      (ct.eraseEnums Γ.prog.enums) toC fromC (T.eraseEnums Γ.prog.enums) cat := by
  unfold CompoundAssignOK at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, LvalueShapeOK.eraseEnums Γ h2, by simpa using h3, by simpa using h4, by ee_simp; rw [h5], ?_⟩
  split at h6
  · rename_i fk heq
    try simp only [heq]
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := h6
    have g9' := ConvPairOK.eraseEnums Γ g9
    have g11' := ConvPairOK.eraseEnums Γ g11
    ee_simp
    refine ⟨g1, g2, g3, by simpa using g4, by simpa using g5, ?_, g7, g8, g9', g10, g11'⟩
    rcases g6 with g6 | g6 <;> simp [g6]
  · rename_i heq
    try simp only [heq]
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := h6
    have g9' : ConvPairOK Γ.eraseEnums toC (l.eraseEnums Γ.prog.enums).ty.ty (ct.eraseEnums Γ.prog.enums).ty ∨
        match bitFieldOperandTy? Γ.eraseEnums (l.eraseEnums Γ.prog.enums) with
        | some bt => ConvPairOK Γ.eraseEnums toC bt (ct.eraseEnums Γ.prog.enums).ty
        | none => False := by
      rcases g9 with g9 | g9
      · exact .inl (by simpa using ConvPairOK.eraseEnums Γ g9)
      · exact .inr (by simpa using bitFieldConv_eraseEnums Γ g9)
    have g10' := ConvPairOK.eraseEnums Γ g10
    ee_simp
    refine ⟨g1, g2, isPromotedArith_eraseEnums (p := Γ.prog) g3, g4, ?_, g6, ?_, g8, g9', g10'⟩
    · rcases g5 with g5 | g5 | ⟨g5, g5a, g5b⟩
      · exact .inl g5
      · exact .inr (.inl g5)
      · exact .inr (.inr ⟨g5, g5a, by rw [g5b, fetchComputeTy?_int Γ g5b]⟩)
    · split
      · rename_i hs; simp only [hs, ↓reduceIte] at g7
        obtain ⟨g7, g7a, g7b, g7c⟩ := g7
        exact ⟨isPromotedArith_eraseEnums (p := Γ.prog) g7, g7a, NoPendingPromotion.eraseEnums Γ g7b,
          by rw [g7c, promotedLvalueTy?_int Γ g7c]⟩
      · rename_i hs; simp only [hs, Bool.false_eq_true, ↓reduceIte] at g7; rw [g7]

theorem PtrCompoundAssignOK.eraseEnums {l idx : Expr} {sz : Nat} {T : QualType} {cat : ValueCat}
    (h : PtrCompoundAssignOK Γ l idx sz T cat) :
    PtrCompoundAssignOK Γ.eraseEnums (l.eraseEnums Γ.prog.enums) (idx.eraseEnums Γ.prog.enums) sz
      (T.eraseEnums Γ.prog.enums) cat := by
  unfold PtrCompoundAssignOK at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, LvalueShapeOK.eraseEnums Γ h2, ?_⟩
  ee_simp
  exact ⟨h3, h4, isPromotedArith_eraseEnums (p := Γ.prog) h5, h6, h7, by rw [h8]⟩

theorem IntPtrAddAssignOK.eraseEnums (H : EnumsErasable Γ.prog) {l q : Expr} {sz : Nat} {fromC : ConvKind}
    {T : QualType} {cat : ValueCat} (h : IntPtrAddAssignOK Γ l q sz fromC T cat) :
    IntPtrAddAssignOK Γ.eraseEnums (l.eraseEnums Γ.prog.enums) (q.eraseEnums Γ.prog.enums) sz fromC
      (T.eraseEnums Γ.prog.enums) cat := by
  unfold IntPtrAddAssignOK at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have h6' := IntPtrFromOK.eraseEnums Γ H h6
  refine ⟨h1, LvalueShapeOK.eraseEnums Γ h2, ?_⟩
  ee_simp
  exact ⟨h3, h4, h5, h6', h7, by rw [h8]⟩

theorem IncDecOK.eraseEnums {l : Expr} {k : ArithKind} {ct T : QualType} {cat : ValueCat}
    (h : IncDecOK Γ l k ct T cat) :
    IncDecOK Γ.eraseEnums (l.eraseEnums Γ.prog.enums) k (ct.eraseEnums Γ.prog.enums) (T.eraseEnums Γ.prog.enums)
      cat := by
  unfold IncDecOK at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, LvalueShapeOK.eraseEnums Γ h2, ?_⟩
  rw [bitFieldOperandTy?_eraseEnums]
  have h4' : match bitFieldOperandTy? Γ l with
      | some bt => commonReal Γ.eraseEnums.target Γ.eraseEnums.prog bt (.int .int) =
          some (ct.eraseEnums Γ.prog.enums).ty
      | none => commonReal Γ.eraseEnums.target Γ.eraseEnums.prog (l.eraseEnums Γ.prog.enums).ty.ty (.int .int) =
          some (ct.eraseEnums Γ.prog.enums).ty := by
    split at h4
    · rename_i bt hb
      obtain ⟨k, rfl⟩ := bitFieldOperandTy?_int Γ hb
      simp only [hb]
      simpa [commonReal_pe] using commonReal_eraseEnums_some h4
    · rename_i hb
      simp only [hb]
      simpa [commonReal_pe] using commonReal_eraseEnums_some h4
  ee_simp
  exact ⟨h3, h4', h5, h6, by rw [h7]⟩

theorem PtrIncDecOK.eraseEnums {l : Expr} {sz : Nat} {T : QualType} {cat : ValueCat}
    (h : PtrIncDecOK Γ l sz T cat) :
    PtrIncDecOK Γ.eraseEnums (l.eraseEnums Γ.prog.enums) sz (T.eraseEnums Γ.prog.enums) cat := by
  unfold PtrIncDecOK at h ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, LvalueShapeOK.eraseEnums Γ h2, ?_⟩
  ee_simp
  exact ⟨h3, h4, by rw [h5]⟩

theorem VMPointeeSize.eraseEnums {ty : CType} {e : Expr} (h : VMPointeeSize Γ ty e) :
    VMPointeeSize Γ.eraseEnums (ty.eraseEnums Γ.prog.enums) (e.eraseEnums Γ.prog.enums) := by
  obtain ⟨q, rfl, h1, h2⟩ := h
  exact ⟨q.eraseEnums Γ.prog.enums, rfl, by simpa using h1,
    by simpa using vlaSizeB_eraseEnums Γ.target Γ.prog _ _ h2⟩

theorem VMPtrCompoundAssignOK.eraseEnums {l idx sz : Expr} {T : QualType} {cat : ValueCat}
    (h : VMPtrCompoundAssignOK Γ l idx sz T cat) :
    VMPtrCompoundAssignOK Γ.eraseEnums (l.eraseEnums Γ.prog.enums) (idx.eraseEnums Γ.prog.enums)
      (sz.eraseEnums Γ.prog.enums) (T.eraseEnums Γ.prog.enums) cat := by
  unfold VMPtrCompoundAssignOK at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have h9' := VMPointeeSize.eraseEnums Γ h9
  refine ⟨h1, LvalueShapeOK.eraseEnums Γ h2, ?_⟩
  ee_simp
  exact ⟨h3, NoPendingPromotion.eraseEnums Γ h4, h5, isPromotedArith_eraseEnums (p := Γ.prog) h6, h7,
    by rw [h8], h9'⟩

theorem VMPtrIncDecOK.eraseEnums {l sz : Expr} {T : QualType} {cat : ValueCat}
    (h : VMPtrIncDecOK Γ l sz T cat) :
    VMPtrIncDecOK Γ.eraseEnums (l.eraseEnums Γ.prog.enums) (sz.eraseEnums Γ.prog.enums)
      (T.eraseEnums Γ.prog.enums) cat := by
  unfold VMPtrIncDecOK at h ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have h5' := VMPointeeSize.eraseEnums Γ h5
  refine ⟨h1, LvalueShapeOK.eraseEnums Γ h2, ?_⟩
  ee_simp
  exact ⟨h3, by rw [h4], h5'⟩

theorem VlaBoundExprOK.eraseEnums {v : LocalVar} {b : String} {size rest : Expr} {T : QualType} {cat : ValueCat}
    (h : VlaBoundExprOK Γ v b size rest T cat) :
    VlaBoundExprOK Γ.eraseEnums (v.eraseEnums Γ.prog.enums) b (size.eraseEnums Γ.prog.enums)
      (rest.eraseEnums Γ.prog.enums) (T.eraseEnums Γ.prog.enums) cat := by
  unfold VlaBoundExprOK at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have h7' := BoundSizeOK.eraseEnums Γ h7
  ee_simp
  exact ⟨h1, h2, by rw [h3], by simpa using h4, by simp [h5], by simpa using h6, h7'⟩

theorem VaArgPackOK.eraseEnums {ft : FunType} {n : Nat} {pack : Expr} (h : VaArgPackOK Γ ft n pack) :
    VaArgPackOK Γ.eraseEnums (ft.eraseEnums Γ.prog.enums) n (pack.eraseEnums Γ.prog.enums) := by
  unfold VaArgPackOK at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  ee_simp
  refine ⟨h1, h2, h3, h4, by simpa using h5, by simpa using h6, by simpa using h7, ?_⟩
  rcases pack with ⟨nd, T, c, l⟩
  cases nd
  case builtin b args name fe => cases b <;> simp_all
  all_goals exact h8.elim

theorem libatomicType_eraseEnums {sizeT : IntKind} {name : String} {ft : FunType}
    (h : libatomicType sizeT name = some ft) : ft.eraseEnums es = ft := by
  unfold libatomicType at h
  split at h <;> cases h <;> rfl

theorem funTypeSameUnqual_eraseEnums {a b : FunType} (h : funTypeSameUnqual a b = true) :
    funTypeSameUnqual (a.eraseEnums es) (b.eraseEnums es) = true := by
  simp only [funTypeSameUnqual, Bool.and_eq_true, beq_iff_eq, FunType.eraseEnums_ret, FunType.eraseEnums_params,
    FunType.eraseEnums_variadic, FunType.eraseEnums_prototyped] at h ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨⟨⟨by rw [QualType.eraseEnums_ty, QualType.eraseEnums_ty, CType.erase_eraseEnums,
    CType.erase_eraseEnums, h1], ?_⟩, h3⟩, h4⟩
  have := congrArg (List.map (CType.eraseEnums es)) h2
  simpa [List.map_map, Function.comp_def, CType.erase_eraseEnums] using this

theorem GeneratedCallOK.eraseEnums {fn : Expr} {ft : FunType} {g : Bool} (h : GeneratedCallOK Γ fn ft g) :
    GeneratedCallOK Γ.eraseEnums (fn.eraseEnums Γ.prog.enums) (ft.eraseEnums Γ.prog.enums) g := by
  unfold GeneratedCallOK generatedCallOK at h ⊢
  simp only [Env.eraseEnums_target, directCallee?_eraseEnums]
  cases g
  · rfl
  · simp only [Bool.not_true, Bool.false_or] at h
    simp only [Bool.not_true, Bool.false_or]
    split at h
    · rename_i hn
      split at h
      · rename_i t ht
        try simp only [hn, ht]
        have := funTypeSameUnqual_eraseEnums (es := Γ.prog.enums) h
        rwa [libatomicType_eraseEnums ht] at this
      · exact absurd h (by simp)
    · exact absurd h (by simp)

theorem TransparentArgOK.eraseEnums (H : EnumsErasable Γ.prog) {a : Expr} {P : QualType}
    (h : TransparentArgOK Γ a P) :
    TransparentArgOK Γ.eraseEnums (a.eraseEnums Γ.prog.enums) (P.eraseEnums Γ.prog.enums) := by
  rcases a with ⟨nd, T, c, l⟩
  cases nd
  case conv k x fc fe =>
    cases k
    case toTransparentUnion =>
      unfold TransparentArgOK at h ⊢
      simp only [Expr.eraseEnums_mk, ExprNode.eraseEnums_conv, Expr.mk_node, Expr.mk_ty, Expr.mk_cat] at h ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      have h2' := Common.eraseEnums Γ H h2
      ee_simp
      refine ⟨h1, h2', h3, h4, h5, by rw [h6], ?_⟩
      generalize T.ty = X at h7 ⊢
      cases X
      case composite ci =>
        simp only [CType.eraseEnums_composite, Program.eraseEnums_composites_getElem?]
        cases hC : Γ.prog.composites[ci]? with
        | none => simp [hC] at h7
        | some C =>
          simp only [hC] at h7
          obtain ⟨g1, g2, m, hm, g3⟩ := h7
          refine ⟨by simpa using g1, by simpa using g2, m.eraseEnums Γ.prog.enums, by simpa using ⟨m, Array.mem_toList_iff.1 hm, rfl⟩, ?_⟩
          rw [transparentMemberTy_eraseEnums, Option.map_map]
          have := congrArg (Option.map (CType.eraseEnums Γ.prog.enums)) g3
          simpa [Option.map_map, Function.comp_def, CType.erase_eraseEnums] using this
      case enum id =>
        rcases CType.eraseEnums_enum_cases (es := Γ.prog.enums) id with ⟨_, h'⟩ | ⟨_, _, _, h'⟩ <;>
          simp only [h'] <;> exact h7
      all_goals exact h7
    all_goals simp [TransparentArgOK]
  all_goals simp [TransparentArgOK]

theorem CallOK.eraseEnums (H : EnumsErasable Γ.prog) {fn : Expr} {args : Array Expr} {ft : FunType}
    {T : QualType} {cat : ValueCat} (h : CallOK Γ fn args ft T cat) :
    CallOK Γ.eraseEnums (fn.eraseEnums Γ.prog.enums) (args.map (Expr.eraseEnums Γ.prog.enums))
      (ft.eraseEnums Γ.prog.enums) (T.eraseEnums Γ.prog.enums) cat := by
  unfold CallOK at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  rw [passedArgs_eraseEnums]
  refine ⟨?_, ?_, h3, by simpa using h4, ?_, ?_, by simpa using h7, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [isVaArgPack_eraseEnums] using h1
  · rcases h2 with h2 | h2
    · exact .inl (by simpa using h2)
    · rcases hb : args.back? with _ | b
      · have : args = #[] := by simpa using hb
        subst this
        exact .inl (by simp [Expr.passedArgs])
      · refine .inr ?_
        have hb' : args.back! = b := by simp [Array.back!_eq_back?, hb]
        have : (args.map (Expr.eraseEnums Γ.prog.enums)).back! = b.eraseEnums Γ.prog.enums := by
          simp [Array.back!_eq_back?, hb]
        rw [this, Array.size_map]
        rw [hb'] at h2
        exact VaArgPackOK.eraseEnums Γ h2
  · ee_simp; rw [h5, ← CType.erase_eraseEnums]; rfl
  · ee_simp; simpa using h6
  · ee_simp; rw [h8]; simp [CType.erase_eraseEnums]
  · intro a ha
    simp only [Array.toList_map, List.mem_map] at ha
    obtain ⟨a, ha, rfl⟩ := ha
    have := h9 a ha
    ee_simp; exact this
  · simpa using h10
  · intro ap hap
    simp only [Array.toList_map, FunType.eraseEnums_prototyped, FunType.eraseEnums_params] at hap
    have hz : ∀ (l : List Expr) (q : List QualType), (l.map (Expr.eraseEnums Γ.prog.enums)).zip
        (if ft.prototyped = true then q.map (QualType.eraseEnums Γ.prog.enums) else []) =
        ((l.zip (if ft.prototyped = true then q else [])).map
          (Prod.map (Expr.eraseEnums Γ.prog.enums) (QualType.eraseEnums Γ.prog.enums))) := by
      intro l q; split <;> simp [List.zip_map]
    rw [hz] at hap
    simp only [List.mem_map] at hap
    obtain ⟨⟨a, P⟩, hm, rfl⟩ := hap
    obtain ⟨g1, g2⟩ := h11 _ hm
    refine ⟨?_, TransparentArgOK.eraseEnums Γ H g2⟩
    simp only [Prod.map_fst, Prod.map_snd]
    ee_simp
    rw [g1]
  · intro a ha
    simp only [Array.toList_map, FunType.eraseEnums_prototyped, FunType.eraseEnums_params, List.length_map,
      ← List.map_drop, List.mem_map] at ha
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨g1, g2, g3⟩ := h12 a ha
    refine ⟨?_, NoPendingPromotion.eraseEnums Γ g2, by simpa [isTransparentArg_eraseEnums] using g3⟩
    ee_simp
    exact isDefaultPromoted_eraseEnums (p := Γ.prog) g1

theorem isVaPtr_eraseEnums (ap : Expr) : isVaPtr (ap.eraseEnums Γ.prog.enums) = isVaPtr ap := by
  unfold isVaPtr
  simp only [Expr.eraseEnums_cat, Expr.eraseEnums_ty, QualType.eraseEnums_ty]
  congr 1
  generalize ap.ty.ty = X
  cases X
  case pointer q => simp
  case enum id =>
    rcases CType.eraseEnums_enum_cases (es := Γ.prog.enums) id with ⟨_, h'⟩ | ⟨_, _, _, h'⟩ <;> simp only [h']
  all_goals rfl

theorem isUnsignedOfWidth_eraseEnums (w : Nat) (ty : CType) :
    isUnsignedOfWidth Γ.eraseEnums w (ty.eraseEnums Γ.prog.enums) = isUnsignedOfWidth Γ w ty := by
  simp only [isUnsignedOfWidth, Env.eraseEnums_prog, Env.eraseEnums_target, intKindOf_pe, intKindOf_eraseEnums]
  cases intKindOf Γ.prog ty <;> rfl

theorem builtinCommonArgs_eraseEnums (d : BuiltinDecl) (args : Array Expr) :
    builtinCommonArgs d (args.map (Expr.eraseEnums Γ.prog.enums)) =
      (builtinCommonArgs d args).map (Expr.eraseEnums Γ.prog.enums) := by
  simp only [builtinCommonArgs, Array.toList_map]
  generalize d.params.toList = ps
  generalize args.toList = as
  induction ps generalizing as with
  | nil => simp
  | cons p ps ih =>
    cases as with
    | nil => simp
    | cons a as =>
      simp only [List.map_cons, List.zip_cons_cons, List.filterMap_cons]
      cases p <;> simp [ih]

theorem isCommonTy_eraseEnums {ty : CType} (h : isCommonTy Γ ty = true) :
    isCommonTy Γ.eraseEnums (ty.eraseEnums Γ.prog.enums) = true := by
  unfold isCommonTy at h ⊢
  simp only [Env.eraseEnums_target, Env.eraseEnums_prog, isComplexTy_eraseEnums, isPointerTy_eraseEnums,
    isRealTy_pe, isRealTy_eraseEnums, commonReal_pe, commonReal_eraseEnums, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq] at h ⊢
  rcases h with (h | h) | ⟨h1, h2⟩
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr ⟨h1, by rw [h2, commonReal_fixed h2]⟩

theorem BuiltinType.toQualType_eraseEnums (t : BuiltinType) :
    t.toQualType.ty.eraseEnums es = t.toQualType.ty := by
  induction t with
  | pointer p q ih => simp [BuiltinType.toQualType, QualType.ofType, ih]
  | _ => rfl

theorem BuiltinType.toQualType_erase_eraseEnums (t : BuiltinType) :
    t.toQualType.ty.erase.eraseEnums es = t.toQualType.ty.erase := by
  rw [← CType.erase_eraseEnums, BuiltinType.toQualType_eraseEnums]

theorem embedderOK_eraseEnums {d : BuiltinDecl} {args : Array Expr} {T : QualType} (h : embedderOK Γ d args T = true) :
    embedderOK Γ.eraseEnums d (args.map (Expr.eraseEnums Γ.prog.enums)) (T.eraseEnums Γ.prog.enums) = true := by
  unfold embedderOK at h ⊢
  simp only [builtinCommonArgs_eraseEnums] at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨⟨⟨⟨⟨⟨by simpa using h1, by simpa using h2⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [Array.all_map]
    refine Eq.trans ?_ h3
    congr 1
    funext a
    simp only [Function.comp_def]
    ee_simp
  · simp only [List.all_eq_true, Array.toList_map, ← List.map_drop, List.mem_map, Array.size_map] at h4 ⊢
    rintro _ ⟨a, ha, rfl⟩
    have := h4 a ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this ⊢
    ee_simp
    exact ⟨isDefaultPromoted_eraseEnums (p := Γ.prog) this.1, NoPendingPromotion.eraseEnums Γ this.2⟩
  · simp only [List.all_eq_true, Array.toList_map] at h5 ⊢
    intro pa hpa
    have hz : d.params.toList.zip (args.toList.map (Expr.eraseEnums Γ.prog.enums)) =
        (d.params.toList.zip args.toList).map (Prod.map id (Expr.eraseEnums Γ.prog.enums)) := by
      rw [← List.zip_map, List.map_id]
    rw [hz, List.mem_map] at hpa
    obtain ⟨⟨q, a⟩, hm, rfl⟩ := hpa
    have := h5 _ hm
    simp only [Prod.map_fst, Prod.map_snd, id] at this ⊢
    cases q
    case typed t =>
      simp only [decide_eq_true_eq] at this ⊢
      ee_simp
      rw [this, BuiltinType.toQualType_erase_eraseEnums]
    case scalar => ee_simp; exact this
    case common => rfl
  · revert h6
    cases builtinCommonArgs d args with
    | nil => simp
    | cons c cs =>
      simp only [List.map_cons, Bool.and_eq_true, List.all_eq_true, List.mem_map, decide_eq_true_eq]
      rintro ⟨h6, h6'⟩
      refine ⟨by simpa using isCommonTy_eraseEnums Γ h6, ?_⟩
      rintro _ ⟨a, ha, rfl⟩
      ee_simp
      rw [h6' a ha]
  · revert h7
    cases d.result with
    | typed t =>
      simp only [decide_eq_true_eq]
      intro h7; ee_simp; rw [h7, BuiltinType.toQualType_erase_eraseEnums]
    | common =>
      cases builtinCommonArgs d args with
      | nil => simp
      | cons c cs => simp only [List.map_cons, decide_eq_true_eq]; intro h7; ee_simp; rw [h7]

theorem MemcpyConstSizeOK.eraseEnums {n : Expr} (h : MemcpyConstSizeOK Γ n) :
    MemcpyConstSizeOK Γ.eraseEnums (n.eraseEnums Γ.prog.enums) := by
  unfold MemcpyConstSizeOK at h ⊢
  rcases n with ⟨nd, T, c, l⟩
  cases nd
  case conv k x fc fe =>
    rcases x with ⟨nx, X, cx, lx⟩
    cases nx
    case intConst v => simpa [intKindOf_pe, isIntegerTy_pe] using h
    all_goals simp
  all_goals simp

theorem bitFieldOwnTy_int {m : Member} {k : IntKind} (h : bitFieldOwnTy Γ.target Γ.prog m = some (.int k)) :
    bitFieldOwnTy Γ.eraseEnums.target Γ.eraseEnums.prog (m.eraseEnums Γ.prog.enums) = some (.int k) := by
  rw [Env.eraseEnums_target, Env.eraseEnums_prog, bitFieldOwnTy_eraseEnums, h]; rfl

set_option maxHeartbeats 1000000 in
theorem BuiltinOK.eraseEnums {b : Builtin} {args : Array Expr} {name : String} {T : QualType} {cat : ValueCat}
    (h : BuiltinOK Γ b args name T cat) :
    BuiltinOK Γ.eraseEnums b (args.map (Expr.eraseEnums Γ.prog.enums)) name (T.eraseEnums Γ.prog.enums) cat := by
  unfold BuiltinOK at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, by simpa using h2, ?_⟩
  rcases args with ⟨l⟩
  simp only [List.map_toArray, Array.toList_map] at h3 ⊢
  cases b
  case embedder =>
    simp only [Env.eraseEnums_prog, Program.eraseEnums_builtins] at h3 ⊢
    split at h3
    · rename_i d hd
      try simp only [hd]
      simpa using embedderOK_eraseEnums Γ h3
    · exact h3.elim
  all_goals
    rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, rest⟩⟩⟩⟩ <;>
      simp only [List.map_cons, List.map_nil] at h3 ⊢ <;> (try exact h3.elim)
  all_goals try
      (try simp only [isVaPtr_eraseEnums Γ])
      (try ee_simp)
      (try simp only [isUnsignedOfWidth_eraseEnums Γ])
      (try ee_close')
      done
  case memcpy.cons.cons.cons.nil =>
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h3
    have g6' := MemcpyConstSizeOK.eraseEnums Γ g6
    ee_simp
    refine ⟨?_, by simp [g2], by rw [g3], g4, g5, g6'⟩
    generalize x.ty.ty = X at g1 ⊢
    generalize y.ty.ty = Y at g1 ⊢
    split at g1
    · simp only [CType.eraseEnums_pointer, QualType.eraseEnums_ty]
      exact ⟨by simp [g1.1], by simp [g1.2]⟩
    · exact g1.elim
  case overflow.cons.cons.cons.nil =>
    obtain ⟨g1, g2, g3, g4, g5⟩ := h3
    ee_simp
    refine ⟨g1, g2, ?_⟩
    generalize z.ty.ty = Z at g3 g4 ⊢
    cases Z
    case pointer q =>
      rcases q with ⟨qt, qq, qw⟩
      refine ⟨?_, ?_, by simp [g5]⟩
      · cases qt
        case enum id => exact g3.2.elim
        all_goals first | (simp at g3; done) | simpa using g3
      · split at g4
        · obtain ⟨g6, g7, g8, g9⟩ := g4
          simp only [CType.eraseEnums_pointer, QualType.eraseEnums_mk] at g9 ⊢
          exact ⟨g6, by simp [g7], by simp [g8], by simp at g9 ⊢; simp [g9]⟩
        · trivial
    all_goals exact g3.elim
  case overflowP.cons.cons.cons.nil =>
    obtain ⟨g1, g2, g3, g4, g5⟩ := h3
    refine ⟨by ee_simp; exact g1, by ee_simp; exact g2, by ee_simp; exact g3, ?_, by simp [g5]⟩
    rw [bitFieldRead?_eraseEnums]
    cases hb : bitFieldRead? Γ z with
    | some m =>
      simp only [hb] at g4
      simp only [Option.map_some]
      obtain ⟨g6, g7⟩ := g4
      refine ⟨?_, by simpa using g7⟩
      split at g6
      · rename_i k heq
        rw [bitFieldOwnTy_int Γ heq]
        exact g6
      · exact g6.elim
    | none =>
      simp only [hb] at g4
      simp only [Option.map_none, Expr.eraseEnums_ty, QualType.eraseEnums_ty, Env.eraseEnums_target]
      generalize z.ty.ty = Z at g4 ⊢
      cases Z
      case int k => exact g4
      all_goals exact g4.elim

theorem SizeofOK.eraseEnums (H : EnumsErasable Γ.prog) {A : QualType} {v : Nat} {T : QualType} {cat : ValueCat}
    (h : SizeofOK Γ A v T cat) :
    SizeofOK Γ.eraseEnums (A.eraseEnums Γ.prog.enums) v (T.eraseEnums Γ.prog.enums) cat := by
  unfold SizeofOK at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  ee_simp
  exact ⟨h1, by simp [h2], by rw [qtyOK_eraseEnums H]; exact h3, h4, h5, h6⟩

theorem AlignofOK.eraseEnums (H : EnumsErasable Γ.prog) {A : QualType} {v : Nat} {T : QualType} {cat : ValueCat}
    (h : AlignofOK Γ A v T cat) :
    AlignofOK Γ.eraseEnums (A.eraseEnums Γ.prog.enums) v (T.eraseEnums Γ.prog.enums) cat := by
  unfold AlignofOK at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  ee_simp
  exact ⟨h1, by simp [h2], by rw [qtyOK_eraseEnums H]; exact h3, h4, h5, h6⟩

theorem VlaSizeofOK.eraseEnums (H : EnumsErasable Γ.prog) {A : QualType} {sz : Expr} {T : QualType}
    {cat : ValueCat} (h : VlaSizeofOK Γ A sz T cat) :
    VlaSizeofOK Γ.eraseEnums (A.eraseEnums Γ.prog.enums) (sz.eraseEnums Γ.prog.enums) (T.eraseEnums Γ.prog.enums)
      cat := by
  unfold VlaSizeofOK at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have h6' := vlaSizeB_eraseEnums Γ.target Γ.prog _ _ h6
  ee_simp
  exact ⟨h1, by simp [h2], by rw [qtyOK_eraseEnums H]; exact h3, h4, h5, h6'⟩

theorem VaArgOK.eraseEnums {ap : Expr} {T : QualType} {cat : ValueCat} (h : VaArgOK Γ ap T cat) :
    VaArgOK Γ.eraseEnums (ap.eraseEnums Γ.prog.enums) (T.eraseEnums Γ.prog.enums) cat := by
  unfold VaArgOK at h ⊢
  rw [isVaPtr_eraseEnums]
  ee_simp
  exact h

theorem AtomicObjOK.eraseEnums {x : Expr} (h : AtomicObjOK Γ x) :
    AtomicObjOK Γ.eraseEnums (x.eraseEnums Γ.prog.enums) := by
  unfold AtomicObjOK at h ⊢
  rw [isRegVarExpr_eraseEnums, Env.eraseEnums_target, Env.eraseEnums_prog,
    (underAligned_eraseEnums Γ.target Γ.prog 64).1]
  ee_simp
  exact h

theorem AtomicLoadOK.eraseEnums {x : Expr} {o : MemOrder} {T : QualType} {cat : ValueCat}
    (h : AtomicLoadOK Γ x o T cat) :
    AtomicLoadOK Γ.eraseEnums (x.eraseEnums Γ.prog.enums) o (T.eraseEnums Γ.prog.enums) cat := by
  unfold AtomicLoadOK at h ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have h2' := AtomicObjOK.eraseEnums Γ h2
  ee_simp
  exact ⟨h1, h2', h3, h4, by rw [h5]⟩

theorem bufferOperandB_eraseEnums (v : Expr) :
    bufferOperandB Γ.eraseEnums (v.eraseEnums Γ.prog.enums) = bufferOperandB Γ v := by
  rcases v with ⟨nd, T, c, l⟩
  cases nd
  case conv k x fc fe =>
    cases k <;> simp [bufferOperandB, isBitFieldB_eraseEnums, isRegVarExpr_eraseEnums]
  all_goals simp [bufferOperandB]

theorem AtomicStoreOK.eraseEnums {x v : Expr} {o : MemOrder} {buf : Bool} {T : QualType} {cat : ValueCat}
    (h : AtomicStoreOK Γ x v o buf T cat) :
    AtomicStoreOK Γ.eraseEnums (x.eraseEnums Γ.prog.enums) (v.eraseEnums Γ.prog.enums) o buf
      (T.eraseEnums Γ.prog.enums) cat := by
  unfold AtomicStoreOK at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have h2' := AtomicObjOK.eraseEnums Γ h2
  rw [bufferOperandB_eraseEnums]
  ee_simp
  refine ⟨h0, h1, h2', h3, h4, by rw [h5], h6, ?_⟩
  rcases h7 with h7 | h7
  · exact .inl h7
  · exact .inr (by rw [h7])

theorem AtomicExchangeOK.eraseEnums {x v : Expr} {buf : Bool} {T : QualType} {cat : ValueCat}
    (h : AtomicExchangeOK Γ x v buf T cat) :
    AtomicExchangeOK Γ.eraseEnums (x.eraseEnums Γ.prog.enums) (v.eraseEnums Γ.prog.enums) buf
      (T.eraseEnums Γ.prog.enums) cat := by
  unfold AtomicExchangeOK at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  have h2' := AtomicObjOK.eraseEnums Γ h2
  rw [bufferOperandB_eraseEnums]
  ee_simp
  exact ⟨h0, h1, h2', h3, by rw [h4], h5, by rw [h6]⟩

theorem RMWOpOK.eraseEnums (H : EnumsErasable Γ.prog) {op : AtomicRMWOp} {A : CType} {v : Expr}
    (h : RMWOpOK Γ op A v) :
    RMWOpOK Γ.eraseEnums (op.eraseEnums Γ.prog.enums) (A.eraseEnums Γ.prog.enums) (v.eraseEnums Γ.prog.enums) := by
  cases op with
  | arith o k ct toC fromC fe =>
    unfold RMWOpOK at h ⊢
    simp only [AtomicRMWOp.eraseEnums_arith] at h ⊢
    split at h
    · rename_i fk heq
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := h
      have g9' := ConvPairOK.eraseEnums Γ g9
      have g11' := ConvPairOK.eraseEnums Γ g11
      try simp only [heq]
      ee_simp
      refine ⟨g1, g2, g3, by simpa using g4, by simpa using g5, ?_, g7, g8, g9', g10, g11'⟩
      rcases g6 with g6 | g6 <;> simp [g6]
    · rename_i heq
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h
      have g7' := ConvPairOK.eraseEnums Γ g7
      have g8' := ConvPairOK.eraseEnums Γ g8
      try simp only [heq]
      ee_simp
      refine ⟨g1, g2, isPromotedArith_eraseEnums (p := Γ.prog) g3, g4, ?_, g6, g7', g8'⟩
      split
      · rename_i hs; simp only [hs, ↓reduceIte] at g5
        obtain ⟨g5a, g5b, g5c⟩ := g5
        refine ⟨isPromotedArith_eraseEnums (p := Γ.prog) g5a, g5b, ?_⟩
        rw [g5c]
        simp only [Option.map_eq_some_iff] at g5c
        obtain ⟨k, _, hk⟩ := g5c
        rw [← hk]; rfl
      · rename_i hs; simp only [hs, Bool.false_eq_true, ↓reduceIte] at g5; rw [g5]
  | nand k ct toC fromC =>
    unfold RMWOpOK at h ⊢
    simp only [AtomicRMWOp.eraseEnums_nand] at h ⊢
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h
    have g6' := ConvPairOK.eraseEnums Γ g6
    have g7' := ConvPairOK.eraseEnums Γ g7
    ee_simp
    exact ⟨g1, g2, isPromotedArith_eraseEnums (p := Γ.prog) g3, g4, by rw [g5], g6', g7'⟩
  | ptrAdd sz s fe =>
    unfold RMWOpOK at h ⊢
    simp only [AtomicRMWOp.eraseEnums_ptrAdd] at h ⊢
    obtain ⟨g1, g2, g3⟩ := h
    ee_simp
    exact ⟨g1, g2, isPromotedArith_eraseEnums (p := Γ.prog) g3⟩
  | intPtrAdd sz fromC =>
    unfold RMWOpOK at h ⊢
    simp only [AtomicRMWOp.eraseEnums_intPtrAdd] at h ⊢
    obtain ⟨g1, g2, g3⟩ := h
    have g3' := IntPtrFromOK.eraseEnums Γ H g3
    ee_simp
    exact ⟨g1, g2, g3'⟩

theorem AtomicRMWOK.eraseEnums (H : EnumsErasable Γ.prog) {op : AtomicRMWOp} {x v : Expr} {T : QualType}
    {cat : ValueCat} (h : AtomicRMWOK Γ op x v T cat) :
    AtomicRMWOK Γ.eraseEnums (op.eraseEnums Γ.prog.enums) (x.eraseEnums Γ.prog.enums) (v.eraseEnums Γ.prog.enums)
      (T.eraseEnums Γ.prog.enums) cat := by
  unfold AtomicRMWOK at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have h2' := AtomicObjOK.eraseEnums Γ h2
  have h4' := RMWOpOK.eraseEnums Γ H h4
  ee_simp
  exact ⟨h1, h2', h3, h4', h5, by rw [h6]⟩

theorem AtomicCmpxchgOK.eraseEnums {x e d : Expr} {s f : MemOrder} {buf wb : Bool} {T : QualType}
    {cat : ValueCat} (h : AtomicCmpxchgOK Γ x e d s f buf wb T cat) :
    AtomicCmpxchgOK Γ.eraseEnums (x.eraseEnums Γ.prog.enums) (e.eraseEnums Γ.prog.enums)
      (d.eraseEnums Γ.prog.enums) s f buf wb (T.eraseEnums Γ.prog.enums) cat := by
  unfold AtomicCmpxchgOK at h ⊢
  obtain ⟨h0, h0', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  have h2' := AtomicObjOK.eraseEnums Γ h2
  rw [bufferOperandB_eraseEnums]
  ee_simp
  exact ⟨h0, h0', h1, h2', h3, h4, h5, by rw [h6], h7, by rw [h8], h9, h10, h11, by simp [h12]⟩

theorem FenceOK.eraseEnums {T : QualType} {cat : ValueCat} (h : FenceOK T cat) :
    FenceOK (T.eraseEnums es) cat := by
  unfold FenceOK at h ⊢
  simpa using h

theorem StmtExprValueOK.eraseEnums {value : Option Expr} {T : QualType} {cat : ValueCat}
    (h : StmtExprValueOK value T cat) :
    StmtExprValueOK (value.map (Expr.eraseEnums es)) (T.eraseEnums es) cat := by
  unfold StmtExprValueOK at h ⊢
  refine ⟨h.1, ?_⟩
  rcases value with _ | v
  · simpa using h.2
  · obtain ⟨h1, h2⟩ := h.2
    simp only [Option.map_some, Expr.eraseEnums_cat, Expr.eraseEnums_ty, QualType.eraseEnums_ty,
      CType.erase_eraseEnums]
    exact ⟨h1, by rw [h2]⟩

theorem LabelsFreshOK.eraseEnums {body : Array Stmt} (h : LabelsFreshOK Γ body) :
    LabelsFreshOK Γ.eraseEnums (body.map (Stmt.eraseEnums Γ.prog.enums)) := by
  unfold LabelsFreshOK at h ⊢
  simpa [labelsOf_eraseEnums] using h

theorem StoreOK.eraseEnums {O : CType} {path : Array SubobjectStep} {v : Expr} (h : StoreOK Γ O path v) :
    StoreOK Γ.eraseEnums (O.eraseEnums Γ.prog.enums) path (v.eraseEnums Γ.prog.enums) := by
  unfold StoreOK at h ⊢
  simp only [Env.eraseEnums_prog, pathType_pe]
  cases hp : pathType Γ.prog O path.toList with
  | none => simp [hp] at h
  | some S =>
    simp only [hp] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [Option.map_some]
    ee_simp
    exact ⟨h1, by rw [h2], h3, h4⟩

theorem StringStepOK.eraseEnums {O : CType} {path : Array SubobjectStep} {units : Array Nat} {count : Nat}
    (h : StringStepOK Γ O path units count) :
    StringStepOK Γ.eraseEnums (O.eraseEnums Γ.prog.enums) path units count := by
  unfold StringStepOK at h ⊢
  simp only [Env.eraseEnums_prog, pathType_pe, Env.eraseEnums_target]
  cases hp : pathType Γ.prog O path.toList with
  | none => simp [hp] at h
  | some S =>
    simp only [hp] at h
    simp only [Option.map_some]
    cases S
    case array e n =>
      cases n
      case fixed n =>
        simp only [CType.eraseEnums_array, QualType.eraseEnums_ty, intKindOf_pe, intKindOf_eraseEnums]
        exact h
      all_goals exact h.elim
    case enum id =>
      rcases CType.eraseEnums_enum_cases (es := Γ.prog.enums) id with ⟨_, h'⟩ | ⟨_, _, _, h'⟩ <;>
        simp only [h'] <;> exact h.elim
    all_goals exact h.elim

theorem CondExprOK.eraseEnums {c : Expr} (h : CondExprOK Γ c) :
    CondExprOK Γ.eraseEnums (c.eraseEnums Γ.prog.enums) := by
  unfold CondExprOK at h ⊢
  ee_simp
  exact h

theorem LeavesOK.eraseEnums {target : Live} {fs : List String} (h : LeavesOK Γ target fs) :
    LeavesOK Γ.eraseEnums target fs := h

theorem CasesOK.eraseEnums {cs : List (CaseLabel × Live)} (h : CasesOK Γ cs) : CasesOK Γ.eraseEnums cs :=
  ⟨h.distinct, h.oneDefault, h.vm⟩

theorem BlockLocalsOK.eraseEnums {locals : Array String} (h : BlockLocalsOK Γ locals) :
    BlockLocalsOK Γ.eraseEnums locals := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun x hx => ?_⟩
  obtain ⟨h3, v, hv, h4, h5⟩ := h2 x hx
  refine ⟨h3, v.eraseEnums Γ.prog.enums, by simpa using ⟨v, hv, rfl⟩, by simpa using h4, ?_⟩
  ee_simp
  simpa using h5

@[simp] theorem GlobalVar.eraseEnums_symbol (g : GlobalVar) : (g.eraseEnums es).symbol = g.symbol := rfl
@[simp] theorem GlobalVar.eraseEnums_type (g : GlobalVar) : (g.eraseEnums es).type = g.type.eraseEnums es := rfl
@[simp] theorem FunctionDecl.eraseEnums_type (f : FunctionDecl) :
    (f.eraseEnums es).type = f.type.eraseEnums es := rfl
@[simp] theorem GlobalVar.eraseEnums_threadLocal (g : GlobalVar) :
    (g.eraseEnums es).threadLocal = g.threadLocal := rfl

theorem AsmRegTyOK_eraseEnums (ty : CType) :
    AsmRegTyOK Γ.eraseEnums (ty.eraseEnums Γ.prog.enums) ↔ AsmRegTyOK Γ ty := by
  unfold AsmRegTyOK
  ee_simp
  exact Iff.rfl

theorem asmMemOperand_eraseEnums (x : Expr) : asmMemOperand (x.eraseEnums es) = asmMemOperand x := by
  simp [asmMemOperand, isBitFieldB_eraseEnums]

theorem asmMemAggregate_eraseEnums (ty : CType) :
    asmMemAggregate Γ.eraseEnums (ty.eraseEnums Γ.prog.enums) = asmMemAggregate Γ ty := by
  unfold asmMemAggregate
  ee_simp
  congr 1
  cases ty
  case enum id =>
    rcases CType.eraseEnums_enum_cases (es := Γ.prog.enums) id with ⟨_, h'⟩ | ⟨_, _, _, h'⟩ <;> simp only [h']
  all_goals rfl

theorem AsmOutputOK.eraseEnums {o : AsmOutput} {x : Expr} (h : AsmOutputOK Γ o x) :
    AsmOutputOK Γ.eraseEnums o (x.eraseEnums Γ.prog.enums) := by
  unfold AsmOutputOK at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨by simpa using h1, by ee_simp; exact h2, by ee_simp; exact h3, h4, h5, fun hr => ?_,
    by simpa [isBitFieldB_eraseEnums] using h7⟩
  rcases h6 hr with ⟨g1, g2⟩ | ⟨g1, g2, g3⟩
  · exact .inl ⟨LvalueShapeOK.eraseEnums Γ g1, by simpa using (AsmRegTyOK_eraseEnums Γ _).2 g2⟩
  · exact .inr ⟨g1, g2, by simpa using (asmMemAggregate_eraseEnums Γ _).symm ▸ g3⟩

/-- Whether `asmSymbolicImm` accepts the pointer constant `y`. -/
def asmSymbolicOK (y : Expr) : Bool :=
  match ptrVal Γ.target Γ.prog false addrFuel y with
  | some (.addr s _) => (Γ.prog.globals.find? (·.symbol == s)).all (!·.threadLocal)
  | some (.int _) => true
  | some (.label ..) | none => false

theorem asmSymbolicImm_def (x : Expr) :
    asmSymbolicImm Γ x = (Γ.target.asm.symbolicImm &&
      if isPointerTy x.ty.ty then asmSymbolicOK Γ x
      else match x.node with
        | .conv .pointerToInt y _ _ =>
          isIntegerTy Γ.prog x.ty.ty && sizeOfTy Γ.target Γ.prog x.ty.ty == some Γ.target.pointer.size &&
            asmSymbolicOK Γ y
        | _ => false) := by
  unfold asmSymbolicImm asmSymbolicOK
  rcases x with ⟨nd, ⟨Tt, q, w⟩, c, l⟩
  cases Tt <;> simp only [isPointerTy, Expr.mk_ty, Expr.mk_node, QualType.mk_ty, ↓reduceIte,
    Bool.false_eq_true] <;> cases nd <;> (try cases ‹ConvKind›) <;> rfl

theorem asmSymbolicOK_eraseEnums (y : Expr) :
    asmSymbolicOK Γ.eraseEnums (y.eraseEnums Γ.prog.enums) = asmSymbolicOK Γ y := by
  have hp := (lvalAddr_ptrVal_eraseEnums Γ.target Γ.prog false addrFuel).2
  have hg : ∀ s, (Γ.prog.eraseEnums.globals.find? (·.symbol == s)) =
      (Γ.prog.globals.find? (·.symbol == s)).map (GlobalVar.eraseEnums Γ.prog.enums) := by
    intro s
    rw [Program.eraseEnums_globals, Array.find?_map]
    rfl
  unfold asmSymbolicOK
  simp only [Env.eraseEnums_target, Env.eraseEnums_prog, hp, hg]
  cases ptrVal Γ.target Γ.prog false addrFuel y with
  | none => rfl
  | some v => cases v <;> simp [Option.all_map]

theorem asmSymbolicImm_eraseEnums (x : Expr) :
    asmSymbolicImm Γ.eraseEnums (x.eraseEnums Γ.prog.enums) = asmSymbolicImm Γ x := by
  rw [asmSymbolicImm_def, asmSymbolicImm_def]
  simp only [Env.eraseEnums_target, Env.eraseEnums_prog, Expr.eraseEnums_ty, QualType.eraseEnums_ty,
    isPointerTy_eraseEnums, asmSymbolicOK_eraseEnums, Expr.eraseEnums_node, isIntegerTy_pe,
    isIntegerTy_eraseEnums, sizeOfTy_pe, sizeOfTy_eraseEnums]
  congr 1
  split
  · rfl
  · cases x.node <;> (try cases ‹ConvKind›) <;> simp [asmSymbolicOK_eraseEnums]

theorem AsmInputOK.eraseEnums {outs : Array AsmOutput} {i : AsmInput} {x : Expr} (h : AsmInputOK Γ outs i x) :
    AsmInputOK Γ.eraseEnums outs i (x.eraseEnums Γ.prog.enums) := by
  unfold AsmInputOK at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  split at h3
  · obtain ⟨g1, g2, g3⟩ := h3
    exact ⟨g1, by simpa using g2, by simpa using (AsmRegTyOK_eraseEnums Γ _).2 g3⟩
  · obtain ⟨g1, g2⟩ := h3
    refine ⟨g1, ?_⟩
    simp only [asmMemOperand_eraseEnums, Expr.eraseEnums_cat, Expr.eraseEnums_ty, QualType.eraseEnums_ty,
      isArrayTy_eraseEnums]
    split at g2
    · rename_i hc; simp only [hc, ↓reduceIte]; exact g2
    · rename_i hc; simp only [hc, Bool.false_eq_true, ↓reduceIte]
      split at g2
      · rename_i hc'; simp only [hc', ↓reduceIte]; exact g2
      · rename_i hc'; simp only [hc', Bool.false_eq_true, ↓reduceIte]
        obtain ⟨g3, g4, g5⟩ := g2
        refine ⟨g3, by simpa using (AsmRegTyOK_eraseEnums Γ _).2 g4, fun hr => ?_⟩
        rcases g5 hr with ⟨g6, g7⟩ | ⟨g6, g7⟩
        · exact .inl ⟨by ee_simp; exact g6, by simpa [isIntConstB_eraseEnums] using g7⟩
        · exact .inr ⟨g6, by rw [asmSymbolicImm_eraseEnums]; exact g7⟩

theorem AsmOK.eraseEnums {a : AsmInfo} {outs ins : Array Expr} (h : AsmOK Γ a outs ins) :
    AsmOK Γ.eraseEnums a (outs.map (Expr.eraseEnums Γ.prog.enums)) (ins.map (Expr.eraseEnums Γ.prog.enums)) := by
  unfold AsmOK at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  have hz : ∀ {α : Type} (l : List α) (xs : Array Expr),
      l.zip (xs.map (Expr.eraseEnums Γ.prog.enums)).toList =
        (l.zip xs.toList).map (Prod.map id (Expr.eraseEnums Γ.prog.enums)) := by
    intro α l xs
    rw [Array.toList_map, ← List.zip_map, List.map_id]
  refine ⟨h1, h2, by simpa using h3, by simpa using h4, h5, h6, h7, h8, h9, ?_, ?_, h12, ?_, h14, ?_, h16, ?_⟩
  · rw [hz]
    simp only [List.mem_map]
    rintro _ ⟨⟨o, x⟩, hm, rfl⟩
    exact AsmOutputOK.eraseEnums Γ (h10 _ hm)
  · rw [hz]
    simp only [List.mem_map]
    rintro _ ⟨⟨i, x⟩, hm, rfl⟩
    exact AsmInputOK.eraseEnums Γ (h11 _ hm)
  · intro m hm x hx
    simp only [Array.getElem?_map, Option.mem_def, Option.map_eq_some_iff] at hx
    obtain ⟨x, hx, rfl⟩ := hx
    simpa using (AsmRegTyOK_eraseEnums Γ _).2 (h13 m hm x hx)
  · rw [asmPinOutputs_eraseEnums, asmPinInputs_eraseEnums]; exact h15
  · rw [hz]
    simp only [List.mem_map]
    rintro _ ⟨⟨i, x⟩, hm, rfl⟩ hr
    rcases h17 _ hm hr with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3, g4⟩
    · exact .inl ⟨g1, by simpa [isIntegerTy_pe] using g2, by simpa [isIntConstB_eraseEnums] using g3⟩
    · exact .inr ⟨g1, by simpa using g2, by simpa [asmSymbolicImm_eraseEnums] using g3,
        by simpa [plainAddress_eraseEnums] using g4⟩

end

end LeanCFrontend.Check
