/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Check.EraseEnums.Values

/-!
# Erasing enumerated types: integer constant expressions (issue #374)

`iceForm` and `iceVal` give the same answers on an expression and its
erasure: integer constant expressions never look inside an enumerated type
except through `intKindOf`, which erasure preserves.
-/
set_option linter.unusedSimpArgs false




namespace LeanCFrontend.Check
open LeanCFrontend.Ast

variable (t : Target) (p : Program)

theorem iceForm_eraseEnums (e : Expr) : iceForm p.eraseEnums (e.eraseEnums p.enums) = iceForm p e := by
  apply Expr.rec (motive_1 := fun e => iceForm p.eraseEnums (e.eraseEnums p.enums) = iceForm p e)
    (motive_2 := fun n => ∀ T c l, iceForm p.eraseEnums ((Expr.mk n T c l).eraseEnums p.enums) = iceForm p (Expr.mk n T c l))
    (motive_3 := fun _ => True) (motive_4 := fun _ => True)
    (motive_5 := fun a => ∀ x ∈ a.toList, iceForm p.eraseEnums (x.eraseEnums p.enums) = iceForm p x)
    (motive_6 := fun _ => True) (motive_7 := fun _ => True) (motive_8 := fun _ => True)
    (motive_9 := fun l => ∀ x ∈ l, iceForm p.eraseEnums (x.eraseEnums p.enums) = iceForm p x)
    (motive_10 := fun _ => True) (motive_11 := fun _ => True)
  case conv =>
    intro k x fc fe _ ih T c l
    rcases x with ⟨nx, X, cx, lx⟩
    cases nx <;> simp_all [iceForm, isIntegerTy_pe]
  case builtin =>
    intro b args name fe ih T c l
    rcases args with ⟨_ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, rest⟩⟩⟩⟩⟩
    · simp [iceForm]
    · simp only [List.mem_singleton, forall_eq] at ih
      simp only [Expr.eraseEnums_mk, ExprNode.eraseEnums_builtin, List.map_toArray, List.map_cons, List.map_nil]
      simp only [iceForm, Expr.mk_ty, QualType.eraseEnums_ty, Expr.eraseEnums_ty, isIntegerTy_eraseEnums,
        isIntegerTy_pe, ih]
    · simp [iceForm]
    · simp only [List.mem_cons, List.mem_singleton, forall_eq_or_imp, forall_eq, List.not_mem_nil,
        or_false] at ih
      simp only [Expr.eraseEnums_mk, ExprNode.eraseEnums_builtin, List.map_toArray, List.map_cons, List.map_nil]
      cases b
      case overflowP =>
        simp only [iceForm, Expr.mk_ty, QualType.eraseEnums_ty, Expr.eraseEnums_ty, isIntegerTy_eraseEnums,
          isIntegerTy_pe, ih, effectFree_eraseEnums]
      all_goals rfl
    · rfl
  all_goals intros
  all_goals first
    | (simp_all [iceForm, isIntegerTy_pe]; done)
    | (rename_i hm; rcases List.mem_cons.1 hm with rfl | hm <;> simp_all)

set_option maxHeartbeats 4000000 in
theorem iceVal_eraseEnums (e : Expr) : iceVal t p.eraseEnums (e.eraseEnums p.enums) = iceVal t p e := by
  apply Expr.rec (motive_1 := fun e => iceVal t p.eraseEnums (e.eraseEnums p.enums) = iceVal t p e)
    (motive_2 := fun n => ∀ T c l, iceVal t p.eraseEnums ((Expr.mk n T c l).eraseEnums p.enums) = iceVal t p (Expr.mk n T c l))
    (motive_3 := fun _ => True) (motive_4 := fun _ => True)
    (motive_5 := fun a => ∀ x ∈ a.toList, iceVal t p.eraseEnums (x.eraseEnums p.enums) = iceVal t p x)
    (motive_6 := fun _ => True) (motive_7 := fun _ => True) (motive_8 := fun _ => True)
    (motive_9 := fun l => ∀ x ∈ l, iceVal t p.eraseEnums (x.eraseEnums p.enums) = iceVal t p x)
    (motive_10 := fun _ => True) (motive_11 := fun _ => True)
  case conv =>
    intro k x fc fe _ ih T c l
    rcases x with ⟨nx, X, cx, lx⟩
    cases nx
    case floatConst =>
      rcases X with ⟨Xt, Xq, Xw⟩
      cases Xt
      case enum id =>
        rcases CType.eraseEnums_enum_cases (es := p.enums) id with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;>
          simp_all [iceVal, intKindOf_pe, intKindOf_eraseEnums]
      all_goals simp_all [iceVal, intKindOf_pe, intKindOf_eraseEnums]
    all_goals (simp_all [iceVal, intKindOf_pe, intKindOf_eraseEnums, isIntegerTy_pe]; try rfl)
  case builtin =>
    intro b args name fe ih T c l
    rcases args with ⟨_ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, rest⟩⟩⟩⟩⟩
    · rfl
    · simp only [List.mem_singleton, forall_eq] at ih
      simp only [Expr.eraseEnums_mk, ExprNode.eraseEnums_builtin, List.map_toArray, List.map_cons, List.map_nil]
      rw [iceVal, iceVal]
      simp only [Expr.mk_ty, QualType.eraseEnums_ty, Expr.eraseEnums_ty, isIntegerTy_eraseEnums,
        isIntegerTy_pe, intKindOf_pe, intKindOf_eraseEnums, ih]
    · rfl
    · simp only [List.mem_cons, List.mem_singleton, forall_eq_or_imp, forall_eq, List.not_mem_nil,
        or_false] at ih
      simp only [Expr.eraseEnums_mk, ExprNode.eraseEnums_builtin, List.map_toArray, List.map_cons, List.map_nil]
      cases b
      case overflowP =>
        rw [iceVal, iceVal]
        simp only [Expr.mk_ty, QualType.eraseEnums_ty, Expr.eraseEnums_ty, isIntegerTy_eraseEnums,
          isIntegerTy_pe, intKindOf_pe, intKindOf_eraseEnums, ih, effectFree_eraseEnums]
      all_goals rfl
    · rfl
  all_goals intros
  all_goals first
    | (simp_all [iceVal, intKindOf_pe, intKindOf_eraseEnums, isIntegerTy_pe, iceForm_eraseEnums]; done)
    | (rename_i hm; rcases List.mem_cons.1 hm with rfl | hm <;> simp_all)


@[simp] theorem CType.eraseEnums_eq_ptrVoid {es : Array EnumInfo} {ty : CType} :
    ty.eraseEnums es = .pointer (.mk .void {} none) ↔ ty = .pointer (.mk .void {} none) := by
  rw [CType.eraseEnums_eq_pointer]
  constructor
  · rintro ⟨⟨t', q', w'⟩, rfl, h⟩
    simp only [QualType.eraseEnums_mk, QualType.mk.injEq, CType.eraseEnums_eq_void] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  · rintro rfl; exact ⟨_, rfl, rfl⟩

theorem isNullPtrConst_eraseEnums (x : Expr) :
    isNullPtrConst t p.eraseEnums (x.eraseEnums p.enums) = isNullPtrConst t p x := by
  rw [isNullPtrConst.eq_def, isNullPtrConst.eq_def, Expr.eraseEnums_ty, Expr.eraseEnums_cat, QualType.eraseEnums_ty,
    iceVal_eraseEnums, isIntegerTy_pe, isIntegerTy_eraseEnums]
  rcases x with ⟨n, T, c, l⟩
  cases n with
  | conv k y fc fe =>
    cases k
    case cast =>
      simp only [Expr.eraseEnums_mk, ExprNode.eraseEnums_conv, CType.erase_eraseEnums, CType.eraseEnums_eq_ptrVoid,
        Expr.eraseEnums_ty, QualType.eraseEnums_ty, CType.eraseEnums_eq_nullptr]
      by_cases h : T.ty.erase = .pointer (.mk .void {} none)
      · simp only [h, CType.eraseEnums_eq_ptrVoid, CType.eraseEnums_pointer, QualType.eraseEnums_mk,
          CType.eraseEnums_void, isNullPtrConst_eraseEnums y]
      · simp [h]
    all_goals (simp [CType.erase_eraseEnums, isIntegerTy_pe, iceVal_eraseEnums]; try rfl)
  | _ => (simp; try rfl)
termination_by sizeOf x
decreasing_by simp_wf; omega

@[simp] theorem StaticInit.eraseEnumsList_eq {es : Array EnumInfo} (l : List StaticInit) :
    StaticInit.eraseEnumsList es l = l.map (StaticInit.eraseEnums es) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [StaticInit.eraseEnumsList, ih]

theorem namedInit_eraseEnums : ∀ x : Expr,
    namedInit p.eraseEnums (x.eraseEnums p.enums) = (namedInit p x).map (StaticInit.eraseEnums p.enums)
  | .mk (.var (.global s none)) _ _ _ => by simp [namedInit, constInit_pe]
  | .mk (.member y c i) _ _ _ => by
    simp only [Expr.eraseEnums_mk, ExprNode.eraseEnums_member, namedInit, namedInit_eraseEnums y]
    rcases namedInit p y with _ | ⟨_ | ⟨ms⟩ | _ | ⟨ms⟩ | ⟨j, v⟩ | _⟩ <;>
      simp [StaticInit.eraseEnums, StaticInit.eraseEnumsList_eq]
    try (split <;> simp)
  | .mk (.var (.local _)) _ _ _ | .mk (.var (.global _ (some _))) _ _ _ => by simp [namedInit]
  | .mk (.intConst _) _ _ _ | .mk (.floatConst _) _ _ _ | .mk (.complexConst ..) _ _ _
  | .mk (.stringLit _) _ _ _ | .mk (.sizeofType ..) _ _ _ | .mk (.alignofType ..) _ _ _
  | .mk (.vlaSizeof ..) _ _ _ | .mk (.vlaBoundExpr ..) _ _ _ | .mk (.conv ..) _ _ _ | .mk (.unary ..) _ _ _
  | .mk (.logNot ..) _ _ _ | .mk (.arith ..) _ _ _ | .mk (.cmp ..) _ _ _ | .mk (.ptrAdd ..) _ _ _
  | .mk (.ptrDiff ..) _ _ _ | .mk (.vmPtrAdd ..) _ _ _ | .mk (.vmPtrDiff ..) _ _ _ | .mk (.logAnd ..) _ _ _
  | .mk (.logOr ..) _ _ _ | .mk (.cond ..) _ _ _ | .mk (.comma ..) _ _ _ | .mk (.deref ..) _ _ _
  | .mk (.addrOf ..) _ _ _ | .mk (.labelAddr ..) _ _ _ | .mk (.bitField ..) _ _ _
  | .mk (.complexPart ..) _ _ _ | .mk (.assign ..) _ _ _ | .mk (.compoundAssign ..) _ _ _
  | .mk (.ptrCompoundAssign ..) _ _ _ | .mk (.intPtrAddAssign ..) _ _ _ | .mk (.incDec ..) _ _ _
  | .mk (.ptrIncDec ..) _ _ _ | .mk (.vmPtrCompoundAssign ..) _ _ _ | .mk (.vmPtrIncDec ..) _ _ _
  | .mk (.call ..) _ _ _ | .mk (.builtin ..) _ _ _ | .mk (.vaArg ..) _ _ _ | .mk (.compoundLit ..) _ _ _
  | .mk (.stmtExpr ..) _ _ _ | .mk (.atomicLoad ..) _ _ _ | .mk (.atomicStore ..) _ _ _
  | .mk (.atomicExchange ..) _ _ _ | .mk (.atomicRMW ..) _ _ _ | .mk (.atomicCompareExchange ..) _ _ _
  | .mk (.atomicFence ..) _ _ _ | .mk (.atomicSignalFence ..) _ _ _ => rfl

theorem arithTruth_eraseEnums (x : Expr) :
    arithTruth t p.eraseEnums (x.eraseEnums p.enums) = arithTruth t p x := by
  have hv := iceVal_eraseEnums t p x
  rcases x with ⟨n, T, c, l⟩
  cases n
  case floatConst b =>
    rcases T with ⟨Tt, Tq, Tw⟩
    cases Tt
    case enum id =>
      rcases CType.eraseEnums_enum_cases (es := p.enums) id with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;>
        simp_all [arithTruth]
    all_goals simp_all [arithTruth]
  case complexConst re im =>
    rcases T with ⟨Tt, Tq, Tw⟩
    cases Tt
    case enum id =>
      rcases CType.eraseEnums_enum_cases (es := p.enums) id with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;>
        simp_all [arithTruth]
    all_goals simp_all [arithTruth]
  case unary op k y =>
    have ih := arithTruth_eraseEnums y
    cases op <;> cases k <;> simp_all [arithTruth]
  all_goals simp_all [arithTruth]
termination_by sizeOf x
decreasing_by simp_wf; omega

theorem lvalAddr_ptrVal_eraseEnums (ld : Bool) : ∀ n : Nat,
    (∀ x : Expr, lvalAddr t p.eraseEnums ld n (x.eraseEnums p.enums) = lvalAddr t p ld n x) ∧
    (∀ x : Expr, ptrVal t p.eraseEnums ld n (x.eraseEnums p.enums) = ptrVal t p ld n x)
  | 0 => ⟨fun _ => by simp [lvalAddr], fun _ => by simp [ptrVal]⟩
  | n + 1 => by
    have ih := lvalAddr_ptrVal_eraseEnums ld n
    refine ⟨fun x => ?_, fun x => ?_⟩
    · rcases x with ⟨nd, T, c, l⟩
      cases nd
      case member y ci i =>
        simp only [Expr.eraseEnums_mk, ExprNode.eraseEnums_member, lvalAddr, ih.1 y, memberOf_pe]
        rcases lvalAddr t p ld n y with _ | ⟨s, o⟩ <;> rcases memberOf p ci i with _ | ⟨C, m⟩ <;> simp
      case deref y sub =>
        simp only [Expr.eraseEnums_mk, ExprNode.eraseEnums_deref, lvalAddr, ih.2 y]
      case complexPart im y =>
        simp only [Expr.eraseEnums_mk, ExprNode.eraseEnums_complexPart, lvalAddr, ih.1 y, Expr.eraseEnums_ty,
          QualType.eraseEnums_ty]
        generalize y.ty.ty = Y
        cases Y
        case enum id =>
          rcases CType.eraseEnums_enum_cases (es := p.enums) id with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;>
            simp only [h] <;> split <;> simp_all
        all_goals simp
      case var v => cases v <;> simp [lvalAddr]
      all_goals simp [lvalAddr]
    · rcases x with ⟨nd, T, c, l⟩
      cases nd
      case addrOf y =>
        rcases y with ⟨ny, Ty, cy, ly⟩
        have h1 := ih.1 (.mk ny Ty cy ly)
        cases ny
        case deref q sub => simp [ptrVal, ih.2 q]
        all_goals
          simp only [Expr.eraseEnums_mk] at h1
          simp_all [ptrVal]
      case conv k y fc fe _ =>
        cases k <;> simp [ptrVal, ih.1 y, ih.2 y, isNullPtrConst_eraseEnums, iceVal_eraseEnums,
          namedInit_eraseEnums]
        rcases namedInit p y with _ | ⟨_ | _ | _ | _ | _ | _⟩ <;> simp [StaticInit.eraseEnums, ih.2]
      case cond cnd a b =>
        simp only [Expr.eraseEnums_mk, ExprNode.eraseEnums_cond, ptrVal, ih.2 cnd, ih.2 a, ih.2 b,
          arithTruth_eraseEnums, weakUndefined_pe, Expr.eraseEnums_ty, QualType.eraseEnums_ty]
        generalize cnd.ty.ty = C
        cases C
        case enum id =>
          rcases CType.eraseEnums_enum_cases (es := p.enums) id with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> simp only [h]
        all_goals simp
      case ptrAdd q k sz sub =>
        simp [ptrVal, ih.2 q, iceVal_eraseEnums]
      all_goals simp [ptrVal]

theorem underAligned_eraseEnums : ∀ n : Nat,
    (∀ x : Expr, underAligned t p.eraseEnums n (x.eraseEnums p.enums) = underAligned t p n x) ∧
    (∀ x : Expr, ptrUnderAligned t p.eraseEnums n (x.eraseEnums p.enums) = ptrUnderAligned t p n x)
  | 0 => ⟨fun _ => by simp [underAligned], fun _ => by simp [ptrUnderAligned]⟩
  | n + 1 => by
    have ih := underAligned_eraseEnums n
    refine ⟨fun x => ?_, fun x => ?_⟩
    · rcases x with ⟨nd, T, c, l⟩
      cases nd
      case member y ci i =>
        simp only [Expr.eraseEnums_mk, ExprNode.eraseEnums_member, underAligned, ih.1 y, memberOf_pe]
        rcases memberOf p ci i with _ | ⟨C, m⟩ <;>
          simp [alignOfTy_pe, alignOfTy_eraseEnums]
        cases alignOfTy t p m.type.ty <;> rfl
      case var v => cases v <;> simp [underAligned]
      all_goals simp [underAligned, ih.1, ih.2]
    · rcases x with ⟨nd, T, c, l⟩
      cases nd
      case conv k y fc fe _ => cases k <;> simp [ptrUnderAligned, ih.1, ih.2]
      case var v => cases v <;> simp [ptrUnderAligned]
      all_goals simp [ptrUnderAligned, ih.1, ih.2]

theorem bitFieldOwnTy_eraseEnums (m : Member) :
    bitFieldOwnTy t p.eraseEnums (m.eraseEnums p.enums) = (bitFieldOwnTy t p m).map (CType.eraseEnums p.enums) := by
  simp only [bitFieldOwnTy, Member.eraseEnums_bitField, Member.eraseEnums_type, QualType.eraseEnums_ty,
    intKindOf_pe, intKindOf_eraseEnums]
  cases m.bitField <;> simp
  cases intKindOf p m.type.ty <;> simp
  split
  · rfl
  · split <;> simp_all

theorem transparentMemberTy_eraseEnums (m : Member) :
    transparentMemberTy t p.eraseEnums (m.eraseEnums p.enums) =
      (transparentMemberTy t p m).map (CType.eraseEnums p.enums) := by
  simp only [transparentMemberTy, Member.eraseEnums_bitField, bitFieldOwnTy_eraseEnums]
  cases m.bitField <;> simp

theorem vlaSizeB_eraseEnums : ∀ (A : CType) (e : Expr), vlaSizeB t p A e = true →
    vlaSizeB t p.eraseEnums (A.eraseEnums p.enums) (e.eraseEnums p.enums) = true
  | .void, _, h | .int _, _, h | .enum _, _, h | .float _, _, h | .complex _, _, h | .pointer _, _, h
  | .function _, _, h | .composite _, _, h | .nullptr, _, h | .atomic .., _, h => by simp [vlaSizeB] at h
  | .array (.mk el q0 w0) n0, e, h => by
    rcases e with ⟨ne, T, c, l⟩
    cases ne
    case arith op k len esz fe =>
      cases op <;> cases k <;> cases c
      all_goals try (simp [vlaSizeB] at h; done)
      simp only [CType.eraseEnums_array, QualType.eraseEnums_mk, Expr.eraseEnums_mk, ExprNode.eraseEnums_arith,
        vlaSizeB, Bool.and_eq_true, beq_iff_eq, QualType.eraseEnums_ty, isVLATy_eraseEnums, sizeOfTy_pe,
        sizeOfTy_eraseEnums] at h ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      refine ⟨⟨⟨h1, by rw [h2]; rfl⟩, ?_⟩, ?_⟩
      · split at h3
        · simp only [Bool.and_eq_true, beq_iff_eq] at h3
          obtain ⟨⟨rfl, h5⟩, h6⟩ := h3
          simp [h5, h6]
        · simp only [Bool.and_eq_true, beq_iff_eq] at h3
          obtain ⟨rfl, h5⟩ := h3
          simp [h5]
        · exact absurd h3 (by simp)
      · split at h4
        · rename_i hv
          simp only [hv, ↓reduceIte]
          exact vlaSizeB_eraseEnums el esz h4
        · rename_i hv
          simp only [hv, Bool.false_eq_true, ↓reduceIte]
          split at h4
          · simp only [Bool.and_eq_true, beq_iff_eq] at h4
            obtain ⟨rfl, h5⟩ := h4
            rename_i hs
            simp [hs, h5]
          · exact absurd h4 (by simp)
    all_goals simp [vlaSizeB] at h

end LeanCFrontend.Check
