/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Check.EraseEnums.Static

/-!
# Erasing enumerated types: functions (issue #374)

The environment of an erased function body is the erasure of the
environment of the body (`Env.ofFunction_eraseEnums`), so the body's
judgement carries over (`StmtWT.eraseEnums`); the conditions on parameters
and locals look at their types only through functions that erasure
preserves.
-/
set_option linter.unusedSimpArgs false

namespace LeanCFrontend.Check
open LeanCFrontend.Ast

variable (t : Target) (p : Program)

theorem arrayElemOK_nonArray' {e : QualType} {n : ArrayLen}
    (hv : ∀ b, n ≠ .variable b) (hf : ∀ k, n ≠ .fixed k) :
    arrayElemOK t p (.array e n) = (sizeOfTy t p (.array e n)).isSome := by
  rcases e with ⟨e, q, w⟩
  cases n <;> simp_all [arrayElemOK]

theorem Env.ofFunction_eraseEnums (f : FunctionDecl) (b : FunctionBody) :
    (Env.ofFunction t p f b).eraseEnums =
      Env.ofFunction t p.eraseEnums (f.eraseEnums p.enums) (b.eraseEnums p.enums) := by
  simp only [Env.eraseEnums, Env.ofFunction, FunctionBody.eraseEnums_params, FunctionBody.eraseEnums_locals,
    FunctionBody.eraseEnums_body, Array.toList_map, List.map_append, List.map_map, Function.comp_def,
    Param.eraseEnums_var, LocalVar.eraseEnums_name, FunctionDecl.eraseEnums_type, FunType.eraseEnums_ret,
    FunType.eraseEnums_variadic, FunctionDecl.eraseEnums_definition, FunctionDecl.eraseEnums_symbol]
  have hl : labelsOf [] [b.body.eraseEnums p.enums] = labelsOf [] [b.body] := by
    simpa using labelsOf_eraseEnums (es := p.enums) [] [b.body]
  rw [hl]

theorem arrayElemOK_pe : ∀ ty : CType, arrayElemOK t p.eraseEnums ty = arrayElemOK t p ty
  | .array (.mk e _ _) (.variable _) => by simp only [arrayElemOK, sizeOfTy_pe, arrayElemOK_pe e]
  | .array (.mk e _ _) (.fixed _) => by simp only [arrayElemOK, sizeOfTy_pe, arrayElemOK_pe e]
  | .array (.mk e q w) .incomplete => by
    rw [arrayElemOK_nonArray' t p.eraseEnums, arrayElemOK_nonArray' t p, sizeOfTy_pe] <;> intros <;> simp_all
  | .array (.mk e q w) .unspecified => by
    rw [arrayElemOK_nonArray' t p.eraseEnums, arrayElemOK_nonArray' t p, sizeOfTy_pe] <;> intros <;> simp_all
  | .void | .int _ | .float _ | .complex _ | .composite _ | .nullptr | .pointer _ | .function _
  | .atomic .. | .enum _ => by
    rw [arrayElemOK_nonArray rfl, arrayElemOK_nonArray rfl, sizeOfTy_pe]

theorem outerBoundOK_eraseEnums (entry : List String) (pa : Param) :
    outerBoundOK t p.eraseEnums entry (pa.eraseEnums p.enums) = outerBoundOK t p entry pa := by
  unfold outerBoundOK
  simp only [Param.eraseEnums_outerBound, Param.eraseEnums_var, LocalVar.eraseEnums_type,
    QualType.eraseEnums_ty]
  cases pa.outerBound with
  | none => rfl
  | some ob =>
    simp only
    congr 1
    generalize pa.var.type.ty = X
    cases X with
    | pointer e => simp [arrayElemOK_pe, arrayElemOK_eraseEnums]
    | atomic b q w =>
      cases b with
      | pointer e => simp [arrayElemOK_pe, arrayElemOK_eraseEnums]
      | enum id =>
        rcases CType.eraseEnums_enum_cases (es := p.enums) id with ⟨_, he⟩ | ⟨en, _, _, he⟩ <;> simp [he]
      | _ => rfl
    | enum id =>
      rcases CType.eraseEnums_enum_cases (es := p.enums) id with ⟨_, he⟩ | ⟨en, _, _, he⟩ <;> simp [he]
    | _ => rfl

theorem regVarOKB_eraseEnums (v : LocalVar) :
    regVarOKB t p.eraseEnums (v.eraseEnums p.enums) = regVarOKB t p v := by
  unfold regVarOKB
  simp only [LocalVar.eraseEnums_asmRegister, LocalVar.eraseEnums_type, QualType.eraseEnums_ty,
    QualType.eraseEnums_quals, LocalVar.eraseEnums_explicitAlign, LocalVar.eraseEnums_notRegisterable,
    LocalVar.eraseEnums_align, alignOfTy_pe, sizeOfTy_pe, alignOfTy_eraseEnums, sizeOfTy_eraseEnums]
  cases v.asmRegister with
  | none => rfl
  | some r =>
    simp only
    generalize v.type.ty = X
    cases X with
    | enum id =>
      rcases CType.eraseEnums_enum_cases (es := p.enums) id with ⟨_, he⟩ | ⟨en, _, _, he⟩ <;> simp [he]
    | float k => cases k <;> rfl
    | _ => rfl

theorem ParamsOK.eraseEnums {f : FunctionDecl} {b : FunctionBody} (h : ParamsOK t p f b)
    (H : EnumsErasable p) : ParamsOK t p.eraseEnums (f.eraseEnums p.enums) (b.eraseEnums p.enums) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun hp => ?_, fun pa hpa => ?_⟩
  · simp only [FunctionDecl.eraseEnums_type, FunType.eraseEnums_prototyped] at hp
    obtain ⟨hs, hc⟩ := h1 hp
    refine ⟨by simpa using hs, fun pq hpq => ?_⟩
    simp only [FunctionBody.eraseEnums_params, FunctionDecl.eraseEnums_type, FunType.eraseEnums_params,
      Array.toList_map, List.zip_map, List.mem_map] at hpq
    obtain ⟨⟨a, c⟩, hac, rfl⟩ := hpq
    simpa using Compatible.eraseEnums (hc (a, c) hac)
  · simp only [FunctionBody.eraseEnums_params, Array.toList_map, List.mem_map] at hpa
    obtain ⟨pa, hpa, rfl⟩ := hpa
    obtain ⟨g1, g2, g3⟩ := h2 pa hpa
    refine ⟨?_, ?_, ?_⟩
    · simpa [tyOK_pe, tyOK_eraseEnums H] using g1
    · simp only [Param.eraseEnums_incoming, Param.eraseEnums_var, LocalVar.eraseEnums_type,
        QualType.eraseEnums_ty, FunctionBody.eraseEnums_knr, knrPromote_pe, knrPromote_eraseEnums]
      rw [CType.erase_eraseEnums, g2]
      split <;> simp [CType.erase_eraseEnums]
    · simp only [FunctionBody.eraseEnums_params, FunctionBody.eraseEnums_body, Array.toList_map,
        List.map_map, Function.comp_def, Param.eraseEnums_var, LocalVar.eraseEnums_name,
        bodyEntryBounds_eraseEnums, outerBoundOK_eraseEnums]
      exact g3

theorem FunctionBodyWT.eraseEnums {f : FunctionDecl} {b : FunctionBody} (h : FunctionBodyWT t p f b)
    (H : EnumsErasable p) :
    FunctionBodyWT t p.eraseEnums (f.eraseEnums p.enums) (b.eraseEnums p.enums) := by
  have hΓ := Env.ofFunction_eraseEnums t p f b
  have hp : (Env.ofFunction t p f b).prog = p := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hΓ, Env.eraseEnums_vars, List.map_map]
    simpa [Function.comp_def] using h.namesUnique
  · intro v hv
    rw [← hΓ, Env.eraseEnums_vars, List.mem_map] at hv
    obtain ⟨v, hv, rfl⟩ := hv
    obtain ⟨g1, g2⟩ := h.varTypes v hv
    simp only [hp, LocalVar.eraseEnums_type, QualType.eraseEnums_ty, tyOK_pe, tyOK_eraseEnums H,
      isCompleteObj_pe, isCompleteObj_eraseEnums, isVLATy_eraseEnums]
    exact ⟨g1, g2⟩
  · obtain ⟨g1, g2⟩ := h.regVars
    refine ⟨fun pa hpa => ?_, fun v hv => ?_⟩
    · simp only [FunctionBody.eraseEnums_params, Array.toList_map, List.mem_map] at hpa
      obtain ⟨pa, hpa, rfl⟩ := hpa
      simpa using g1 pa hpa
    · simp only [FunctionBody.eraseEnums_locals, Array.toList_map, List.mem_map] at hv
      obtain ⟨v, hv, rfl⟩ := hv
      rw [regVarOKB_eraseEnums]; exact g2 v hv
  · exact ParamsOK.eraseEnums t p h.params H
  · rw [← hΓ, Env.eraseEnums_labels]; exact h.labelsUnique
  · simpa [bodyBinders, bindersS_eraseEnums] using h.bindersUnique
  · simpa [isBlockStmt_eraseEnums] using h.isBlock
  · simpa [forInits_all.2 b.body |>.1] using h.forInits
  · simpa [bufferForms_all.2.2.2.2.1 b.body] using h.bufferForms
  · rw [← hΓ]
    have := StmtWT.eraseEnums h.body (by rw [hp]; exact H)
    simpa [hp] using this

theorem FunctionWT.eraseEnums {f : FunctionDecl} (h : FunctionWT t p f) (H : EnumsErasable p) :
    FunctionWT t p.eraseEnums (f.eraseEnums p.enums) where
  type := by
    have := tyOK_eraseEnums (t := t) H (.function f.type)
    simp only [CType.eraseEnums_function] at this
    rw [FunctionDecl.eraseEnums_type, tyOK_pe, this]; exact h.type
  bodyIsDef := by simpa using h.bodyIsDef
  body := by
    intro b' hb'
    simp only [FunctionDecl.eraseEnums_body, Option.map_eq_some_iff] at hb'
    obtain ⟨b, hb, rfl⟩ := hb'
    exact FunctionBodyWT.eraseEnums t p (h.body b hb) H
