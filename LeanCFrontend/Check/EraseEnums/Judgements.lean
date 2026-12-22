/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Check.EraseEnums.Local

/-!
# Erasing enumerated types: the judgements (issue #374)

A well-typed expression, initialisation step, statement or body stays well
typed when its enumerated types are erased, in the erased environment
(`Env.eraseEnums`), provided `EnumsErasable` holds of the program.
-/

set_option linter.unusedSimpArgs false

namespace LeanCFrontend.Check
open LeanCFrontend.Ast

section
variable {Γ : Env}

theorem mem_vars_eraseEnums {v : LocalVar} (h : v ∈ Γ.vars) :
    v.eraseEnums Γ.prog.enums ∈ Γ.eraseEnums.vars :=
  List.mem_map_of_mem h

theorem Array.mem_toList_map' {α β : Type} {f : α → β} {a : Array α} {x : α} (h : x ∈ a.toList) :
    f x ∈ (a.map f).toList := by
  simpa using List.mem_map_of_mem h

theorem varType_eraseEnums {T U : QualType} (h : T.erase = U.erase ∨ U.incompleteView.map QualType.erase = some T.erase) :
    (T.eraseEnums es).erase = (U.eraseEnums es).erase ∨
      (U.eraseEnums es).incompleteView.map QualType.erase = some (T.eraseEnums es).erase := by
  rw [QualType.erase_eraseEnums, QualType.erase_eraseEnums, incompleteView_eraseEnums, Option.map_map]
  rcases h with h | h
  · exact .inl (by rw [h])
  · refine .inr ?_
    have := congrArg (Option.map (QualType.eraseEnums es)) h
    simpa [Option.map_map, Function.comp_def, QualType.erase_eraseEnums] using this

theorem erase_eq_eraseEnums {a b : QualType} (h : a.erase = b.erase) :
    (a.eraseEnums es).erase = (b.eraseEnums es).erase := by
  rw [QualType.erase_eraseEnums, QualType.erase_eraseEnums, h]

end

mutual

theorem ExprWT.eraseEnums : ∀ {Γ : Env} {e : Expr}, ExprWT Γ e → EnumsErasable Γ.prog →
    ExprWT Γ.eraseEnums (e.eraseEnums Γ.prog.enums)
  | Γ, _, .varLocal h0 h1 h2 h3 h4 h5, H =>
    .varLocal (Common.eraseEnums Γ H h0) h1 h2 (mem_vars_eraseEnums h3) h4 (varType_eraseEnums h5)
  | Γ, _, .varGlobal h0 h1 h2 h3 h4 h5, H =>
    .varGlobal (Common.eraseEnums Γ H h0) h1 (Array.mem_toList_map' h2) h3 (by simpa using h4)
      (by simpa using Compatible.eraseEnums h5)
  | Γ, _, .varFunction h0 h1 h2 h3 h4 h5, H =>
    .varFunction (Common.eraseEnums Γ H h0) h1 (Array.mem_toList_map' h2) h3 (by simpa using h4)
      (by simpa using Compatible.eraseEnums h5)
  | Γ, _, .varSharedGlobal h0 h1 h2 h3 h4 h5 h6 h7, H =>
    .varSharedGlobal (Common.eraseEnums Γ H h0) h1 (Array.mem_toList_map' h2) h3 h4
      (let ⟨o, ho, hs⟩ := h5; ⟨_, Array.mem_toList_map' ho, hs⟩) (by simpa using h6) (by simpa using Compatible.eraseEnums h7)
  | Γ, _, .varSharedFunction h0 h1 h2 h3 h4 h5 h6 h7, H =>
    .varSharedFunction (Common.eraseEnums Γ H h0) h1 (Array.mem_toList_map' h2) h3 h4
      (let ⟨o, ho, hs⟩ := h5; ⟨_, Array.mem_toList_map' ho, hs⟩) (by simpa using h6) (by simpa using Compatible.eraseEnums h7)
  | Γ, _, .intConst h0 h1, H => .intConst (Common.eraseEnums Γ H h0) (IntConstOK.eraseEnums Γ h1)
  | Γ, _, .sizeofType h0 h1, H => .sizeofType (Common.eraseEnums Γ H h0) (SizeofOK.eraseEnums Γ H h1)
  | Γ, _, .alignofType h0 h1, H => .alignofType (Common.eraseEnums Γ H h0) (AlignofOK.eraseEnums Γ H h1)
  | Γ, _, .vlaSizeof h0 h1 h2, H =>
    .vlaSizeof (Common.eraseEnums Γ H h0) (VlaSizeofOK.eraseEnums Γ H h1) (ExprWT.eraseEnums h2 H)
  | Γ, _, .floatConst h0 h1, H => .floatConst (Common.eraseEnums Γ H h0) (FloatConstOK.eraseEnums Γ h1)
  | Γ, _, .complexConst h0 h1, H => .complexConst (Common.eraseEnums Γ H h0) (ComplexConstOK.eraseEnums h1)
  | Γ, _, .stringLit h0 h1 h2 h3 h4, H =>
    .stringLit (Common.eraseEnums Γ H h0) h1 h2 h3 (StringTypeOK.eraseEnums h4)
  | Γ, _, .conv h0 h1 h2 h3 h5 h4, H =>
    .conv (Common.eraseEnums Γ H h0) h1 (ConvOK.eraseEnums Γ h2) (CastFlagOK.eraseEnums Γ h3) h5
      (ExprWT.eraseEnums h4 H)
  | Γ, _, .unary h0 h1 h2, H => .unary (Common.eraseEnums Γ H h0) (UnaryOK.eraseEnums Γ h1) (ExprWT.eraseEnums h2 H)
  | Γ, _, .logNot h0 h1 h2, H =>
    .logNot (Common.eraseEnums Γ H h0) (LogNotOK.eraseEnums Γ h1) (ExprWT.eraseEnums h2 H)
  | Γ, _, .arith h0 h1 h2 h3, H =>
    .arith (Common.eraseEnums Γ H h0) (ArithOK.eraseEnums Γ h1) (ExprWT.eraseEnums h2 H) (ExprWT.eraseEnums h3 H)
  | Γ, _, .cmp h0 h1 h2 h3, H =>
    .cmp (Common.eraseEnums Γ H h0) (CmpOK.eraseEnums Γ h1) (ExprWT.eraseEnums h2 H) (ExprWT.eraseEnums h3 H)
  | Γ, _, .ptrAdd h0 h1 h2 h3, H =>
    .ptrAdd (Common.eraseEnums Γ H h0) (PtrAddOK.eraseEnums Γ h1) (ExprWT.eraseEnums h2 H) (ExprWT.eraseEnums h3 H)
  | Γ, _, .ptrDiff h0 h1 h2 h3, H =>
    .ptrDiff (Common.eraseEnums Γ H h0) (PtrDiffOK.eraseEnums Γ h1) (ExprWT.eraseEnums h2 H)
      (ExprWT.eraseEnums h3 H)
  | Γ, _, .vmPtrAdd h0 h1 h2 h3 h4, H =>
    .vmPtrAdd (Common.eraseEnums Γ H h0) (VMPtrAddOK.eraseEnums Γ h1) (ExprWT.eraseEnums h2 H)
      (ExprWT.eraseEnums h3 H) (ExprWT.eraseEnums h4 H)
  | Γ, _, .vmPtrDiff h0 h1 h2 h3 h4, H =>
    .vmPtrDiff (Common.eraseEnums Γ H h0) (VMPtrDiffOK.eraseEnums Γ h1) (ExprWT.eraseEnums h2 H)
      (ExprWT.eraseEnums h3 H) (ExprWT.eraseEnums h4 H)
  | Γ, _, .logAnd h0 h1 h2 h3, H =>
    .logAnd (Common.eraseEnums Γ H h0) (LogicOK.eraseEnums Γ h1) (ExprWT.eraseEnums h2 H) (ExprWT.eraseEnums h3 H)
  | Γ, _, .logOr h0 h1 h2 h3, H =>
    .logOr (Common.eraseEnums Γ H h0) (LogicOK.eraseEnums Γ h1) (ExprWT.eraseEnums h2 H) (ExprWT.eraseEnums h3 H)
  | Γ, _, .cond h0 h1 h2 h3 h4, H =>
    .cond (Common.eraseEnums Γ H h0) (CondOK.eraseEnums Γ h1) (ExprWT.eraseEnums h2 H) (ExprWT.eraseEnums h3 H)
      (ExprWT.eraseEnums h4 H)
  | Γ, _, .comma h0 h1 h2 h3, H =>
    .comma (Common.eraseEnums Γ H h0) (CommaOK.eraseEnums Γ h1) (ExprWT.eraseEnums h2 H) (ExprWT.eraseEnums h3 H)
  | Γ, _, .deref h0 h1 h2, H => .deref (Common.eraseEnums Γ H h0) (DerefOK.eraseEnums Γ h1) (ExprWT.eraseEnums h2 H)
  | Γ, _, .addrOf h0 h1 h2 h3, H =>
    .addrOf (Common.eraseEnums Γ H h0) (AddrOfOK.eraseEnums Γ h1) (by rw [isRegVarExpr_eraseEnums]; exact h2)
      (ExprWT.eraseEnums h3 H)
  | Γ, _, .labelAddr h0 h1, H => .labelAddr (Common.eraseEnums Γ H h0) (LabelAddrOK.eraseEnums Γ h1)
  | Γ, _, .member h0 h1 h2, H =>
    .member (Common.eraseEnums Γ H h0) (MemberOK.eraseEnums Γ h1) (ExprWT.eraseEnums h2 H)
  | Γ, _, .bitField h0 h1 h2, H =>
    .bitField (Common.eraseEnums Γ H h0) (MemberOK.eraseEnums Γ h1) (ExprWT.eraseEnums h2 H)
  | Γ, _, .complexPart h0 h1 h2, H =>
    .complexPart (Common.eraseEnums Γ H h0) (ComplexPartOK.eraseEnums Γ h1) (ExprWT.eraseEnums h2 H)
  | Γ, _, .assign h0 h1 h2 h3 h4, H =>
    .assign (Common.eraseEnums Γ H h0) (AssignOK.eraseEnums Γ h1) (by simpa using not_constWithin_eraseEnums h2)
      (ExprWT.eraseEnums h3 H) (ExprWT.eraseEnums h4 H)
  | Γ, _, .compoundAssign h0 h1 h2 h3 h4, H =>
    .compoundAssign (Common.eraseEnums Γ H h0) (CompoundAssignOK.eraseEnums Γ h1)
      (by simpa using not_constWithin_eraseEnums h2) (ExprWT.eraseEnums h3 H) (ExprWT.eraseEnums h4 H)
  | Γ, _, .ptrCompoundAssign h0 h1 h2 h3 h4, H =>
    .ptrCompoundAssign (Common.eraseEnums Γ H h0) (PtrCompoundAssignOK.eraseEnums Γ h1)
      (by simpa using not_constWithin_eraseEnums h2) (ExprWT.eraseEnums h3 H) (ExprWT.eraseEnums h4 H)
  | Γ, _, .intPtrAddAssign h0 h1 h2 h3 h4, H =>
    .intPtrAddAssign (Common.eraseEnums Γ H h0) (IntPtrAddAssignOK.eraseEnums Γ h1)
      (by simpa using not_constWithin_eraseEnums h2) (ExprWT.eraseEnums h3 H) (ExprWT.eraseEnums h4 H)
  | Γ, _, .incDec h0 h1 h2 h3, H =>
    .incDec (Common.eraseEnums Γ H h0) (IncDecOK.eraseEnums Γ h1) (by simpa using not_constWithin_eraseEnums h2)
      (ExprWT.eraseEnums h3 H)
  | Γ, _, .ptrIncDec h0 h1 h2 h3, H =>
    .ptrIncDec (Common.eraseEnums Γ H h0) (PtrIncDecOK.eraseEnums Γ h1)
      (by simpa using not_constWithin_eraseEnums h2) (ExprWT.eraseEnums h3 H)
  | Γ, _, .vmPtrCompoundAssign h0 h1 h2 h3 h4 h5, H =>
    .vmPtrCompoundAssign (Common.eraseEnums Γ H h0) (VMPtrCompoundAssignOK.eraseEnums Γ h1)
      (by simpa using not_constWithin_eraseEnums h2) (ExprWT.eraseEnums h3 H) (ExprWT.eraseEnums h4 H)
      (ExprWT.eraseEnums h5 H)
  | Γ, _, .vmPtrIncDec h0 h1 h2 h3 h4, H =>
    .vmPtrIncDec (Common.eraseEnums Γ H h0) (VMPtrIncDecOK.eraseEnums Γ h1)
      (by simpa using not_constWithin_eraseEnums h2) (ExprWT.eraseEnums h3 H) (ExprWT.eraseEnums h4 H)
  | Γ, _, .vlaBoundExpr h0 h1 h2 h3 h4 h5, H =>
    .vlaBoundExpr (Common.eraseEnums Γ H h0) h1 (mem_vars_eraseEnums h2) (VlaBoundExprOK.eraseEnums Γ h3)
      (ExprWT.eraseEnums h4 H) (ExprWT.eraseEnums h5 H)
  | Γ, .mk (.call fn args ft g) T cat loc, .call h0 h1 h2 h3 h4, H => by
    simp only [Expr.eraseEnums_mk, ExprNode.eraseEnums_call]
    refine .call (Common.eraseEnums Γ H h0) (CallOK.eraseEnums Γ H h1) (GeneratedCallOK.eraseEnums Γ h2)
      (ExprWT.eraseEnums h3 H) ?_
    intro a ha hv
    simp only [Array.toList_map, List.mem_map] at ha
    obtain ⟨a, ha, rfl⟩ := ha
    rw [argOperand_eraseEnums]
    exact ExprWT.eraseEnums (h4 a ha (by simpa [isVaArgPack_eraseEnums] using hv)) H
  | Γ, .mk (.builtin b args name fe) T cat loc, .builtin h0 h1 h2, H => by
    simp only [Expr.eraseEnums_mk, ExprNode.eraseEnums_builtin]
    refine .builtin (Common.eraseEnums Γ H h0) (BuiltinOK.eraseEnums Γ h1) ?_
    intro a ha
    simp only [Array.toList_map, List.mem_map] at ha
    obtain ⟨a, ha, rfl⟩ := ha
    exact ExprWT.eraseEnums (h2 a ha) H
  | Γ, _, .vaArg h0 h1 h2, H => .vaArg (Common.eraseEnums Γ H h0) (VaArgOK.eraseEnums Γ h1) (ExprWT.eraseEnums h2 H)
  | Γ, .mk (.compoundLit n init) T cat loc, .compoundLit (v := v) h0 h1 h2 h3 h4 h5 h6, H => by
    simp only [Expr.eraseEnums_mk, ExprNode.eraseEnums_compoundLit]
    refine .compoundLit (v := v.eraseEnums Γ.prog.enums) (Common.eraseEnums Γ H h0) h1 h2
      (mem_vars_eraseEnums h3) h4 (erase_eq_eraseEnums h5) ?_
    intro s hs
    simp only [Array.toList_map, List.mem_map] at hs
    obtain ⟨s, hs, rfl⟩ := hs
    simpa using InitStepWT.eraseEnums (h6 s hs) H
  | Γ, .mk (.stmtExpr locals body value) T cat loc, .stmtExpr h0 h1 h2 h3 h4 h5, H => by
    simp only [Expr.eraseEnums_mk, ExprNode.eraseEnums_stmtExpr]
    have e := Env.eraseEnums_enterStmtExpr Γ locals body
    refine .stmtExpr (Common.eraseEnums Γ H h0) (StmtExprValueOK.eraseEnums h1) (BlockLocalsOK.eraseEnums Γ h2)
      (LabelsFreshOK.eraseEnums Γ h3) ?_ ?_
    · rw [← e, Array.toList_map]
      exact StmtsWT.eraseEnums h4 H
    · intro v hv
      simp only [Option.map_eq_some_iff] at hv
      obtain ⟨v, hv, rfl⟩ := hv
      rw [← e]
      exact ExprWT.eraseEnums (h5 v hv) H
  | Γ, _, .atomicLoad h0 h1 h2, H =>
    .atomicLoad (Common.eraseEnums Γ H h0) (AtomicLoadOK.eraseEnums Γ h1) (ExprWT.eraseEnums h2 H)
  | Γ, _, .atomicStore h0 h1 h2 h3 h4, H =>
    .atomicStore (Common.eraseEnums Γ H h0) (AtomicStoreOK.eraseEnums Γ h1)
      (by simpa using not_constWithin_eraseEnums h2) (ExprWT.eraseEnums h3 H) (ExprWT.eraseEnums h4 H)
  | Γ, _, .atomicExchange h0 h1 h2 h3 h4, H =>
    .atomicExchange (Common.eraseEnums Γ H h0) (AtomicExchangeOK.eraseEnums Γ h1)
      (by simpa using not_constWithin_eraseEnums h2) (ExprWT.eraseEnums h3 H) (ExprWT.eraseEnums h4 H)
  | Γ, _, .atomicRMW h0 h1 h2 h3 h4, H =>
    .atomicRMW (Common.eraseEnums Γ H h0) (AtomicRMWOK.eraseEnums Γ h1)
      (by simpa using not_constWithin_eraseEnums h2) (ExprWT.eraseEnums h3 H) (ExprWT.eraseEnums h4 H)
  | Γ, _, .atomicCompareExchange h0 h1 h2 h3 h4 h5 h6, H =>
    .atomicCompareExchange (Common.eraseEnums Γ H h0) (AtomicCmpxchgOK.eraseEnums Γ h1)
      (by simpa using not_constWithin_eraseEnums h2) (by simpa using not_constWithin_eraseEnums h3)
      (ExprWT.eraseEnums h4 H) (ExprWT.eraseEnums h5 H) (ExprWT.eraseEnums h6 H)
  | Γ, _, .atomicFence h0 h1, H => .atomicFence (Common.eraseEnums Γ H h0) (FenceOK.eraseEnums h1)
  | Γ, _, .atomicSignalFence h0 h1, H => .atomicSignalFence (Common.eraseEnums Γ H h0) (FenceOK.eraseEnums h1)

theorem InitStepWT.eraseEnums : ∀ {Γ : Env} {O : CType} {s : InitStep}, InitStepWT Γ O s →
    EnumsErasable Γ.prog → InitStepWT Γ.eraseEnums (O.eraseEnums Γ.prog.enums) (s.eraseEnums Γ.prog.enums)
  | Γ, _, _, .store h0 h1, H => .store (StoreOK.eraseEnums Γ h0) (ExprWT.eraseEnums h1 H)
  | Γ, _, _, .zero h0, H => .zero (by simpa [pathType_pe] using h0)
  | Γ, _, _, .string h0, H => .string (StringStepOK.eraseEnums Γ h0)

theorem StmtWT.eraseEnums : ∀ {Γ : Env} {s : Stmt}, StmtWT Γ s → EnumsErasable Γ.prog →
    StmtWT Γ.eraseEnums (s.eraseEnums Γ.prog.enums)
  | Γ, _, .expr h0 h1, H => .expr (by simpa using h0) (ExprWT.eraseEnums h1 H)
  | Γ, .init n steps, .init (v := v) h0 h1 h2 h3 h4, H => by
    simp only [Stmt.eraseEnums_init]
    refine .init (v := v.eraseEnums Γ.prog.enums) h0 h1 (mem_vars_eraseEnums h2) h3 ?_
    intro s hs
    simp only [Array.toList_map, List.mem_map] at hs
    obtain ⟨s, hs, rfl⟩ := hs
    simpa using InitStepWT.eraseEnums (h4 s hs) H
  | Γ, .block locals body, .block h0 h1, H => by
    simp only [Stmt.eraseEnums_block]
    refine .block (BlockLocalsOK.eraseEnums Γ h0) ?_
    rw [Array.toList_map]
    exact StmtsWT.eraseEnums h1 H
  | Γ, _, .ite h0 h1 h2 h3, H =>
    .ite (CondExprOK.eraseEnums Γ h0) (ExprWT.eraseEnums h1 H) (StmtWT.eraseEnums h2 H) (StmtWT.eraseEnums h3 H)
  | Γ, _, .while h0 h1 h2, H => .while (CondExprOK.eraseEnums Γ h0) (ExprWT.eraseEnums h1 H) (StmtWT.eraseEnums h2 H)
  | Γ, _, .doWhile h0 h1 h2, H =>
    .doWhile (CondExprOK.eraseEnums Γ h0) (ExprWT.eraseEnums h1 H) (StmtWT.eraseEnums h2 H)
  | Γ, .for cnd step s init, .«for» h0 h1 h2 h3, H => by
    simp only [Stmt.eraseEnums_for]
    refine .«for» ?_ ?_ ?_ (StmtWT.eraseEnums h3 H)
    · intro c hc
      simp only [Option.map_eq_some_iff] at hc
      obtain ⟨c, hc, rfl⟩ := hc
      exact CondExprOK.eraseEnums Γ (h0 c hc)
    · intro c hc
      simp only [Option.map_eq_some_iff] at hc
      obtain ⟨c, hc, rfl⟩ := hc
      exact ExprWT.eraseEnums (h1 c hc) H
    · intro c hc
      simp only [Option.map_eq_some_iff] at hc
      obtain ⟨c, hc, rfl⟩ := hc
      exact ExprWT.eraseEnums (h2 c hc) H
  | Γ, .switch e s, .switch h0 h1 h2 h3 h4, H => by
    simp only [Stmt.eraseEnums_switch]
    refine .switch (by simpa using h0) (by simpa using switchKindOf_eraseEnums h1) (ExprWT.eraseEnums h2 H) ?_
      (StmtWT.eraseEnums h4 H)
    rw [Env.eraseEnums_vmLive, casesAcc_eraseEnums]
    exact CasesOK.eraseEnums Γ h3
  | Γ, _, .case h0 h1 h2 h3 h4, H => .case h0 h1 h2 h3 (StmtWT.eraseEnums h4 H)
  | Γ, _, .default h0 h1, H => .default h0 (StmtWT.eraseEnums h1 H)
  | Γ, _, .label h0, H => .label (StmtWT.eraseEnums h0 H)
  | Γ, _, .goto h0 h1, H => .goto h0 h1
  | Γ, _, .computedGoto h0 h1, H => .computedGoto (ComputedGotoOK.eraseEnums Γ h0) (ExprWT.eraseEnums h1 H)
  | Γ, _, .«break» h0 h1, H => .«break» h0 h1
  | Γ, _, .«continue» h0 h1, H => .«continue» h0 h1
  | Γ, _, .retNone h0 h1, H => .retNone (by simp [h0]) h1
  | Γ, .ret (some e), .retSome h0 h1 h2 h3 h4, H => by
    simp only [Stmt.eraseEnums_ret, Option.map_some]
    refine .retSome (by simpa using h0) ?_ (by simpa using h2) h3 (ExprWT.eraseEnums h4 H)
    simp only [Expr.eraseEnums_ty, QualType.eraseEnums_ty, Env.eraseEnums_ret, CType.nonAtomic_eraseEnums,
      CType.erase_eraseEnums]
    rw [h1]
  | Γ, _, .null, H => .null
  | Γ, .vlaExit fs j, .vlaExit h0 h1 h2 h3, H => by
    simp only [Stmt.eraseEnums_vlaExit]
    refine .vlaExit h0 h1 (by simpa [isJump_eraseEnums] using h2) ?_
    have := StmtWT.eraseEnums h3 H
    rwa [Env.eraseEnums_frees_set] at this
  | Γ, .asm a outs ins, .asm h0 h1 h2 h3, H => by
    simp only [Stmt.eraseEnums_asm]
    refine .asm (AsmOK.eraseEnums Γ h0) ?_ ?_ ?_
    · intro x hx
      simp only [Array.toList_map, List.mem_map] at hx
      obtain ⟨x, hx, rfl⟩ := hx
      exact ExprWT.eraseEnums (h1 x hx) H
    · intro x hx
      simp only [Array.toList_map, List.mem_map] at hx
      obtain ⟨x, hx, rfl⟩ := hx
      simpa using not_constWithin_eraseEnums (h2 x hx)
    · intro x hx
      simp only [Array.toList_map, List.mem_map] at hx
      obtain ⟨x, hx, rfl⟩ := hx
      exact ExprWT.eraseEnums (h3 x hx) H
  | Γ, _, .pragma, H => .pragma

theorem StmtsWT.eraseEnums : ∀ {Γ : Env} {ss : List Stmt}, StmtsWT Γ ss → EnumsErasable Γ.prog →
    StmtsWT Γ.eraseEnums (ss.map (Stmt.eraseEnums Γ.prog.enums))
  | Γ, _, .nil h0, H => .nil h0
  | Γ, _, .free h0 h1, H => .free h0 h1
  | Γ, s :: ss, .cons h0 h1, H => by
    simp only [List.map_cons]
    refine .cons (StmtWT.eraseEnums h0 H) ?_
    rw [← Env.eraseEnums_after]
    exact StmtsWT.eraseEnums h1 H
  | Γ, .vlaBound b e :: ss, .bound h0 h1 h2 h3 h4 h5 h6 h7, H => by
    simp only [List.map_cons, Stmt.eraseEnums_vlaBound]
    refine .bound h0 (mem_vars_eraseEnums h1) h2 (by simp [h3]) (by simpa using h4) (BoundSizeOK.eraseEnums Γ h5)
      (ExprWT.eraseEnums h6 H) ?_
    have := StmtsWT.eraseEnums h7 H
    rwa [Env.eraseEnums_after, Stmt.eraseEnums_vlaBound] at this
  | Γ, .vlaAlloc x size align :: ss, .alloc h0 h1 h2 h3 h4 h5 h6 h7 h8 h9, H => by
    simp only [List.map_cons, Stmt.eraseEnums_vlaAlloc]
    refine .alloc (mem_vars_eraseEnums h0) h1 h2 (by simpa using h3)
      (by simpa using vlaSizeB_eraseEnums Γ.target Γ.prog _ _ h4) h5 (by simpa using h6) ?_
      (ExprWT.eraseEnums h8 H) ?_
    · obtain ⟨a, ha, ha'⟩ := h7
      exact ⟨a, by simpa [alignOfTy_pe, alignOfTy_eraseEnums] using ha, ha'⟩
    · have := StmtsWT.eraseEnums h9 H
      rwa [Env.eraseEnums_after, Stmt.eraseEnums_vlaAlloc] at this
  | Γ, .vmDecl x :: ss, .vmDecl h0 h1 h2 h3 h4 h5, H => by
    simp only [List.map_cons, Stmt.eraseEnums_vmDecl]
    refine .vmDecl h0 (mem_vars_eraseEnums h1) h2 (by simpa using h3) (by simpa using h4) ?_
    have := StmtsWT.eraseEnums h5 H
    rwa [Env.eraseEnums_after, Stmt.eraseEnums_vmDecl] at this
  | Γ, .vmStatic x T :: ss, .vmStatic h0 h1 h2 h3 h4 h5 h6 h7, H => by
    simp only [List.map_cons, Stmt.eraseEnums_vmStatic]
    refine .vmStatic (Array.mem_toList_map' h0) h1 h2 (by simpa using h3) (by simpa using h4) (by simpa using h5)
      (by simpa using Compatible.eraseEnums h6) ?_
    have := StmtsWT.eraseEnums h7 H
    rwa [Env.eraseEnums_after, Stmt.eraseEnums_vmStatic] at this

end

end LeanCFrontend.Check
