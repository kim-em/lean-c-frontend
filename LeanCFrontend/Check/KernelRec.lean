/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Check.WellTyped

/-!
# Checker functions written with the recursors

`decide +kernel` runs the checker in the kernel, which unfolds a function
defined by structural recursion over the mutual block of expressions and
statements through its `brecOn` table and the `casesOn` of an
88-constructor block at every node, and one defined by well-founded
recursion through `WellFounded.fix` and the sizes of the terms. Most of
the cost of the passes over whole function bodies was that (issue #410).
Here those passes, and the per-node functions the deciders of the local
conditions call most, are written with the recursors (`Stmt.rec`,
`CType.rec`, ...), each with a proof that it computes the same thing as
the definition in `WellTyped`; the compiled code uses the definitions
themselves (`@[csimp]`). `Checker` decides through these forms:

* `forInitsK`, `bufferFormsK`, `bodyBindersK`: `forInitsS`,
  `bufferFormsS` and `bodyBinders`, which `checkFunction` checks of a body
  (`forInitsK_eq`, `bufferFormsK_eq`, `bodyBindersK_eq`);
* `bitFieldReadK`: `bitFieldRead?`, for `NoPendingPromotion` and
  `IntPromotionOK` (`bitFieldReadK_eq`);
* `tyOKK`, `typeBoundsK`: `tyOK` and `typeBounds`, for `Common`
  (`tyOKK_eq`, `typeBoundsK_eq`).

The minor premises of the block's recursors are in its constructor order:
`Expr`, `ExprNode`, `InitStep`, `Stmt`, then the nested `Array`, `Option`
and `List` types. Each `...Rec%` macro applies a recursor to them, so that
the function on each type of the block (`...E`, `...N`, `...S`, ...) is the
recursor of that type with the same motives and minor premises, and the
proof (`..._spec`) is by the recursor too: at a constructor, the
definition's equation and the induction hypotheses rewrite the one side
into the other.
-/

namespace LeanCFrontend.Check
open LeanCFrontend.Ast

/-! ## Binders of a body -/

/-- The binders of an initialisation step, onto `acc` (`bindersIs`). -/
def bindersI (acc : List String × List String) : InitStep → List String × List String
  | .store _ v => bindersE acc v
  | _ => acc

theorem bindersIs_nil (acc : List String × List String) : bindersIs acc [] = acc := by
  simp [bindersIs]

theorem bindersIs_cons (acc : List String × List String) (h : InitStep) (t : List InitStep) :
    bindersIs acc (h :: t) = bindersIs (bindersI acc h) t := by
  cases h <;> simp [bindersIs, bindersI]

/-- The recursor application of `bindersK`: the motives and minor premises. -/
local macro "bindersKRec%" r:ident : term => `(@$r
    (fun _ => List String × List String → List String × List String) (fun _ => List String × List String → List String × List String) (fun _ => List String × List String → List String × List String) (fun _ => List String × List String → List String × List String) (fun _ => List String × List String → List String × List String) (fun _ => List String × List String → List String × List String) (fun _ => List String × List String → List String × List String) (fun _ => List String × List String → List String × List String) (fun _ => List String × List String → List String × List String) (fun _ => List String × List String → List String × List String) (fun _ => List String × List String → List String × List String)
    (fun a_node a_ty a_cat a_loc a_node_ih => fun acc => a_node_ih acc)
    (fun a_v => fun acc => acc)
    (fun a_value => fun acc => acc)
    (fun a_v => fun acc => acc)
    (fun a_re a_im => fun acc => acc)
    (fun a_symbol => fun acc => acc)
    (fun a_operand a_value a_erasedVM => fun acc => acc)
    (fun a_operand a_value a_erasedVM => fun acc => acc)
    (fun a_operand a_size a_size_ih => fun acc => a_size_ih acc)
    (fun a_bound a_size a_rest a_size_ih a_rest_ih => fun acc => a_rest_ih (a_size_ih acc))
    (fun a_kind a_e a_fromCast a_fenvAccess a_replaced a_e_ih => fun acc => a_e_ih acc)
    (fun a_op a_kind a_e a_e_ih => fun acc => a_e_ih acc)
    (fun a_e a_e_ih => fun acc => a_e_ih acc)
    (fun a_op a_kind a_lhs a_rhs a_fenvAccess a_lhs_ih a_rhs_ih => fun acc => a_rhs_ih (a_lhs_ih acc))
    (fun a_op a_kind a_lhs a_rhs a_fenvAccess a_lhs_ih a_rhs_ih => fun acc => a_rhs_ih (a_lhs_ih acc))
    (fun a_ptr a_idx a_elemSize a_subtract a_ptr_ih a_idx_ih => fun acc => a_idx_ih (a_ptr_ih acc))
    (fun a_lhs a_rhs a_elemSize a_lhs_ih a_rhs_ih => fun acc => a_rhs_ih (a_lhs_ih acc))
    (fun a_ptr a_idx a_elemSize a_subtract a_ptr_ih a_idx_ih a_elemSize_ih => fun acc => a_elemSize_ih (a_idx_ih (a_ptr_ih acc)))
    (fun a_lhs a_rhs a_elemSize a_lhs_ih a_rhs_ih a_elemSize_ih => fun acc => a_elemSize_ih (a_rhs_ih (a_lhs_ih acc)))
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => fun acc => a_rhs_ih (a_lhs_ih acc))
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => fun acc => a_rhs_ih (a_lhs_ih acc))
    (fun a_c a_t a_e a_c_ih a_t_ih a_e_ih => fun acc => a_e_ih (a_t_ih (a_c_ih acc)))
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => fun acc => a_rhs_ih (a_lhs_ih acc))
    (fun a_e a_subscript a_e_ih => fun acc => a_e_ih acc)
    (fun a_e a_e_ih => fun acc => a_e_ih acc)
    (fun a_function a_label => fun acc => acc)
    (fun a_e a_composite a_index a_e_ih => fun acc => a_e_ih acc)
    (fun a_e a_composite a_index a_e_ih => fun acc => a_e_ih acc)
    (fun a_imag a_e a_e_ih => fun acc => a_e_ih acc)
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => fun acc => a_rhs_ih (a_lhs_ih acc))
    (fun a_op a_kind a_lhs a_rhs a_computeType a_toCompute a_fromCompute a_fenvAccess a_lhs_ih a_rhs_ih => fun acc => a_rhs_ih (a_lhs_ih acc))
    (fun a_lhs a_idx a_elemSize a_subtract a_lhs_ih a_idx_ih => fun acc => a_idx_ih (a_lhs_ih acc))
    (fun a_lhs a_ptr a_elemSize a_fromCompute a_lhs_ih a_ptr_ih => fun acc => a_ptr_ih (a_lhs_ih acc))
    (fun a_pre a_inc a_lhs a_kind a_computeType a_fenvAccess a_lhs_ih => fun acc => a_lhs_ih acc)
    (fun a_pre a_inc a_lhs a_elemSize a_lhs_ih => fun acc => a_lhs_ih acc)
    (fun a_lhs a_idx a_elemSize a_subtract a_lhs_ih a_idx_ih a_elemSize_ih => fun acc => a_elemSize_ih (a_idx_ih (a_lhs_ih acc)))
    (fun a_pre a_inc a_lhs a_elemSize a_lhs_ih a_elemSize_ih => fun acc => a_elemSize_ih (a_lhs_ih acc))
    (fun a_fn a_args a_fnType a_generated a_fn_ih a_args_ih => fun acc => a_args_ih (a_fn_ih acc))
    (fun a_b a_args a_name a_fenvAccess a_args_ih => fun acc => a_args_ih acc)
    (fun a_ap a_ap_ih => fun acc => a_ap_ih acc)
    (fun a_name a_init a_init_ih => fun acc => a_init_ih acc)
    (fun a_locals a_body a_value a_body_ih a_value_ih => fun acc => a_value_ih (a_body_ih (a_locals.toList ++ acc.1, acc.2)))
    (fun a_obj a_order a_buffer a_obj_ih => fun acc => a_obj_ih acc)
    (fun a_obj a_val a_order a_buffer a_obj_ih a_val_ih => fun acc => a_val_ih (a_obj_ih acc))
    (fun a_obj a_val a_order a_buffer a_obj_ih a_val_ih => fun acc => a_val_ih (a_obj_ih acc))
    (fun a_op a_obj a_val a_fetchOld a_order a_obj_ih a_val_ih => fun acc => a_val_ih (a_obj_ih acc))
    (fun a_obj a_expected a_desired a_weak a_success a_failure a_buffer a_writeBack a_obj_ih a_expected_ih a_desired_ih => fun acc => a_desired_ih (a_expected_ih (a_obj_ih acc)))
    (fun a_order => fun acc => acc)
    (fun a_order => fun acc => acc)
    (fun a_path a_value a_value_ih => fun acc => a_value_ih acc)
    (fun a_path => fun acc => acc)
    (fun a_path a_units a_count => fun acc => acc)
    (fun a_e a_e_ih => fun acc => a_e_ih acc)
    (fun a_name a_steps a_steps_ih => fun acc => a_steps_ih acc)
    (fun a_locals a_body a_body_ih => fun acc => a_body_ih (a_locals.toList ++ acc.1, acc.2))
    (fun a_c a_t a_e a_c_ih a_t_ih a_e_ih => fun acc => a_e_ih (a_t_ih (a_c_ih acc)))
    (fun a_c a_body a_c_ih a_body_ih => fun acc => a_body_ih (a_c_ih acc))
    (fun a_body a_c a_body_ih a_c_ih => fun acc => a_c_ih (a_body_ih acc))
    (fun a_cond a_step a_body a_init a_cond_ih a_step_ih a_body_ih => fun acc => a_body_ih (a_step_ih (a_cond_ih acc)))
    (fun a_e a_body a_e_ih a_body_ih => fun acc => a_body_ih (a_e_ih acc))
    (fun a_lo a_hi a_s a_s_ih => fun acc => a_s_ih acc)
    (fun a_s a_s_ih => fun acc => a_s_ih acc)
    (fun a_name a_s a_s_ih => fun acc => a_s_ih (acc.1, a_name :: acc.2))
    (fun a_name => fun acc => acc)
    (fun a_target a_target_ih => fun acc => a_target_ih acc)
    (fun acc => acc)
    (fun acc => acc)
    (fun a_e a_e_ih => fun acc => a_e_ih acc)
    (fun acc => acc)
    (fun a_bound a_size a_size_ih => fun acc => a_size_ih acc)
    (fun a_name a_size a_align a_size_ih => fun acc => a_size_ih (a_name :: acc.1, acc.2))
    (fun a_names => fun acc => acc)
    (fun a_names a_jump a_jump_ih => fun acc => a_jump_ih acc)
    (fun a_name => fun acc => acc)
    (fun a_symbol a_type => fun acc => acc)
    (fun a_info a_outputs a_inputs a_outputs_ih a_inputs_ih => fun acc => a_inputs_ih (a_outputs_ih acc))
    (fun a_directive => fun acc => acc)
    (fun a_toList a_toList_ih => fun acc => a_toList_ih acc)
    (fun a_toList a_toList_ih => fun acc => a_toList_ih acc)
    (fun a_toList a_toList_ih => fun acc => a_toList_ih acc)
    (fun acc => acc)
    (fun a_val a_val_ih => fun acc => a_val_ih acc)
    (fun acc => acc)
    (fun a_head a_tail a_head_ih a_tail_ih => fun acc => a_tail_ih (a_head_ih acc))
    (fun acc => acc)
    (fun a_head a_tail a_head_ih a_tail_ih => fun acc => a_tail_ih (a_head_ih acc))
    (fun acc => acc)
    (fun a_head a_tail a_head_ih a_tail_ih => fun acc => a_tail_ih (a_head_ih acc)))

noncomputable def bindersKE : Expr → List String × List String → List String × List String := bindersKRec% Expr.rec
noncomputable def bindersKN : ExprNode → List String × List String → List String × List String := bindersKRec% ExprNode.rec
noncomputable def bindersKI : InitStep → List String × List String → List String × List String := bindersKRec% InitStep.rec
noncomputable def bindersKS : Stmt → List String × List String → List String × List String := bindersKRec% Stmt.rec
noncomputable def bindersKEa : Array Expr → List String × List String → List String × List String := bindersKRec% Expr.rec_1
noncomputable def bindersKIa : Array InitStep → List String × List String → List String × List String := bindersKRec% Expr.rec_2
noncomputable def bindersKSa : Array Stmt → List String × List String → List String × List String := bindersKRec% Expr.rec_3
noncomputable def bindersKO : Option Expr → List String × List String → List String × List String := bindersKRec% Expr.rec_4
noncomputable def bindersKEs : List Expr → List String × List String → List String × List String := bindersKRec% Expr.rec_5
noncomputable def bindersKIs : List InitStep → List String × List String → List String × List String := bindersKRec% Expr.rec_6
noncomputable def bindersKSs : List Stmt → List String × List String → List String × List String := bindersKRec% Expr.rec_7


set_option linter.unusedSimpArgs false in
theorem bindersK_spec : ∀ s : Stmt, ∀ acc, bindersS acc s = bindersKS s acc :=
  @Stmt.rec (fun x => ∀ acc, bindersE acc x = bindersKE x acc) (fun x => ∀ acc, bindersN acc x = bindersKN x acc) (fun x => ∀ acc, bindersI acc x = bindersKI x acc) (fun x => ∀ acc, bindersS acc x = bindersKS x acc) (fun x => ∀ acc, bindersEs acc x.toList = bindersKEa x acc) (fun x => ∀ acc, bindersIs acc x.toList = bindersKIa x acc) (fun x => ∀ acc, bindersSs acc x.toList = bindersKSa x acc) (fun x => ∀ acc, bindersO acc x = bindersKO x acc) (fun x => ∀ acc, bindersEs acc x = bindersKEs x acc) (fun x => ∀ acc, bindersIs acc x = bindersKIs x acc) (fun x => ∀ acc, bindersSs acc x = bindersKSs x acc)
    (fun a_node a_ty a_cat a_loc a_node_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_v => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_value => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_v => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_re a_im => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_symbol => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_operand a_value a_erasedVM => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_operand a_value a_erasedVM => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_operand a_size a_size_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_bound a_size a_rest a_size_ih a_rest_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_kind a_e a_fromCast a_fenvAccess a_replaced a_e_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_op a_kind a_e a_e_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_e a_e_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_op a_kind a_lhs a_rhs a_fenvAccess a_lhs_ih a_rhs_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_op a_kind a_lhs a_rhs a_fenvAccess a_lhs_ih a_rhs_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_ptr a_idx a_elemSize a_subtract a_ptr_ih a_idx_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_lhs a_rhs a_elemSize a_lhs_ih a_rhs_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_ptr a_idx a_elemSize a_subtract a_ptr_ih a_idx_ih a_elemSize_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_lhs a_rhs a_elemSize a_lhs_ih a_rhs_ih a_elemSize_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_c a_t a_e a_c_ih a_t_ih a_e_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_e a_subscript a_e_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_e a_e_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_function a_label => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_e a_composite a_index a_e_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_e a_composite a_index a_e_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_imag a_e a_e_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_op a_kind a_lhs a_rhs a_computeType a_toCompute a_fromCompute a_fenvAccess a_lhs_ih a_rhs_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_lhs a_idx a_elemSize a_subtract a_lhs_ih a_idx_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_lhs a_ptr a_elemSize a_fromCompute a_lhs_ih a_ptr_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_pre a_inc a_lhs a_kind a_computeType a_fenvAccess a_lhs_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_pre a_inc a_lhs a_elemSize a_lhs_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_lhs a_idx a_elemSize a_subtract a_lhs_ih a_idx_ih a_elemSize_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_pre a_inc a_lhs a_elemSize a_lhs_ih a_elemSize_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_fn a_args a_fnType a_generated a_fn_ih a_args_ih => by obtain ⟨a_args⟩ := a_args; intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_b a_args a_name a_fenvAccess a_args_ih => by obtain ⟨a_args⟩ := a_args; intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_ap a_ap_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_name a_init a_init_ih => by obtain ⟨a_init⟩ := a_init; intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_locals a_body a_value a_body_ih a_value_ih => by obtain ⟨a_body⟩ := a_body; intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_obj a_order a_buffer a_obj_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_obj a_val a_order a_buffer a_obj_ih a_val_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_obj a_val a_order a_buffer a_obj_ih a_val_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_op a_obj a_val a_fetchOld a_order a_obj_ih a_val_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_obj a_expected a_desired a_weak a_success a_failure a_buffer a_writeBack a_obj_ih a_expected_ih a_desired_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_order => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_order => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_path a_value a_value_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_path => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_path a_units a_count => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_e a_e_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_name a_steps a_steps_ih => by obtain ⟨a_steps⟩ := a_steps; intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_locals a_body a_body_ih => by obtain ⟨a_body⟩ := a_body; intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_c a_t a_e a_c_ih a_t_ih a_e_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_c a_body a_c_ih a_body_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_body a_c a_body_ih a_c_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_cond a_step a_body a_init a_cond_ih a_step_ih a_body_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_e a_body a_e_ih a_body_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_lo a_hi a_s a_s_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_s a_s_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_name a_s a_s_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_name => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_target a_target_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_e a_e_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_bound a_size a_size_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_name a_size a_align a_size_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_names => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_names a_jump a_jump_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_name => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_symbol a_type => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_info a_outputs a_inputs a_outputs_ih a_inputs_ih => by obtain ⟨a_outputs⟩ := a_outputs; obtain ⟨a_inputs⟩ := a_inputs; intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_directive => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_toList a_toList_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_toList a_toList_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_toList a_toList_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_val a_val_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_head a_tail a_head_ih a_tail_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_head a_tail a_head_ih a_tail_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_head a_tail a_head_ih a_tail_ih => by intro acc; (try simp only [bindersE, bindersN, bindersI, bindersS, bindersO, bindersEs, bindersSs, bindersIs_cons, bindersIs_nil] at *) <;> (try simp only [*]) <;> rfl)

/-! ## First clauses of `for` statements -/

/-- `forInitsIs` of one initialisation step. -/
def forInitsI : InitStep → Bool
  | .store _ v => forInitsE v
  | _ => true

/-- `forInitsBody` of one statement of a block's body. -/
def forInitsItem : Stmt → Bool
  | .for c st s _ => forInitsO c && forInitsO st && forInitsS s
  | s => forInitsS s

theorem forInitsIs_nil : forInitsIs [] = true := by simp [forInitsIs]

theorem forInitsIs_cons (h : InitStep) (t : List InitStep) :
    forInitsIs (h :: t) = (forInitsI h && forInitsIs t) := by
  cases h <;> simp [forInitsIs, forInitsI]

theorem forInitsBody_nil : forInitsBody [] = true := by simp [forInitsBody]

theorem forInitsBody_cons (s : Stmt) (t : List Stmt) :
    forInitsBody (s :: t) = (forInitsItem s && forInitsBody t) := by
  cases s <;> simp [forInitsBody, forInitsItem]

/-- The recursor application of `forInitsK`: the motives and minor premises. -/
local macro "forInitsKRec%" r:ident : term => `(@$r
    (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool × Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool × Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool × Bool)
    (fun a_node a_ty a_cat a_loc a_node_ih => a_node_ih)
    (fun a_v => true)
    (fun a_value => true)
    (fun a_v => true)
    (fun a_re a_im => true)
    (fun a_symbol => true)
    (fun a_operand a_value a_erasedVM => true)
    (fun a_operand a_value a_erasedVM => true)
    (fun a_operand a_size a_size_ih => a_size_ih)
    (fun a_bound a_size a_rest a_size_ih a_rest_ih => a_size_ih && a_rest_ih)
    (fun a_kind a_e a_fromCast a_fenvAccess a_replaced a_e_ih => a_e_ih)
    (fun a_op a_kind a_e a_e_ih => a_e_ih)
    (fun a_e a_e_ih => a_e_ih)
    (fun a_op a_kind a_lhs a_rhs a_fenvAccess a_lhs_ih a_rhs_ih => a_lhs_ih && a_rhs_ih)
    (fun a_op a_kind a_lhs a_rhs a_fenvAccess a_lhs_ih a_rhs_ih => a_lhs_ih && a_rhs_ih)
    (fun a_ptr a_idx a_elemSize a_subtract a_ptr_ih a_idx_ih => a_ptr_ih && a_idx_ih)
    (fun a_lhs a_rhs a_elemSize a_lhs_ih a_rhs_ih => a_lhs_ih && a_rhs_ih)
    (fun a_ptr a_idx a_elemSize a_subtract a_ptr_ih a_idx_ih a_elemSize_ih => a_ptr_ih && a_idx_ih && a_elemSize_ih)
    (fun a_lhs a_rhs a_elemSize a_lhs_ih a_rhs_ih a_elemSize_ih => a_lhs_ih && a_rhs_ih && a_elemSize_ih)
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => a_lhs_ih && a_rhs_ih)
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => a_lhs_ih && a_rhs_ih)
    (fun a_c a_t a_e a_c_ih a_t_ih a_e_ih => a_c_ih && a_t_ih && a_e_ih)
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => a_lhs_ih && a_rhs_ih)
    (fun a_e a_subscript a_e_ih => a_e_ih)
    (fun a_e a_e_ih => a_e_ih)
    (fun a_function a_label => true)
    (fun a_e a_composite a_index a_e_ih => a_e_ih)
    (fun a_e a_composite a_index a_e_ih => a_e_ih)
    (fun a_imag a_e a_e_ih => a_e_ih)
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => a_lhs_ih && a_rhs_ih)
    (fun a_op a_kind a_lhs a_rhs a_computeType a_toCompute a_fromCompute a_fenvAccess a_lhs_ih a_rhs_ih => a_lhs_ih && a_rhs_ih)
    (fun a_lhs a_idx a_elemSize a_subtract a_lhs_ih a_idx_ih => a_lhs_ih && a_idx_ih)
    (fun a_lhs a_ptr a_elemSize a_fromCompute a_lhs_ih a_ptr_ih => a_lhs_ih && a_ptr_ih)
    (fun a_pre a_inc a_lhs a_kind a_computeType a_fenvAccess a_lhs_ih => a_lhs_ih)
    (fun a_pre a_inc a_lhs a_elemSize a_lhs_ih => a_lhs_ih)
    (fun a_lhs a_idx a_elemSize a_subtract a_lhs_ih a_idx_ih a_elemSize_ih => a_lhs_ih && a_idx_ih && a_elemSize_ih)
    (fun a_pre a_inc a_lhs a_elemSize a_lhs_ih a_elemSize_ih => a_lhs_ih && a_elemSize_ih)
    (fun a_fn a_args a_fnType a_generated a_fn_ih a_args_ih => a_fn_ih && a_args_ih)
    (fun a_b a_args a_name a_fenvAccess a_args_ih => a_args_ih)
    (fun a_ap a_ap_ih => a_ap_ih)
    (fun a_name a_init a_init_ih => a_init_ih)
    (fun a_locals a_body a_value a_body_ih a_value_ih => a_body_ih.1 && a_value_ih)
    (fun a_obj a_order a_buffer a_obj_ih => a_obj_ih)
    (fun a_obj a_val a_order a_buffer a_obj_ih a_val_ih => a_obj_ih && a_val_ih)
    (fun a_obj a_val a_order a_buffer a_obj_ih a_val_ih => a_obj_ih && a_val_ih)
    (fun a_op a_obj a_val a_fetchOld a_order a_obj_ih a_val_ih => a_obj_ih && a_val_ih)
    (fun a_obj a_expected a_desired a_weak a_success a_failure a_buffer a_writeBack a_obj_ih a_expected_ih a_desired_ih => a_obj_ih && a_expected_ih && a_desired_ih)
    (fun a_order => true)
    (fun a_order => true)
    (fun a_path a_value a_value_ih => a_value_ih)
    (fun a_path => true)
    (fun a_path a_units a_count => true)
    (fun a_e a_e_ih => (a_e_ih, a_e_ih))
    (fun a_name a_steps a_steps_ih => (a_steps_ih, a_steps_ih))
    (fun a_locals a_body a_body_ih => (forClausePlaced a_locals.toList a_body.toList && a_body_ih.2, forClausePlaced a_locals.toList a_body.toList && a_body_ih.2))
    (fun a_c a_t a_e a_c_ih a_t_ih a_e_ih => (a_c_ih && a_t_ih.1 && a_e_ih.1, a_c_ih && a_t_ih.1 && a_e_ih.1))
    (fun a_c a_body a_c_ih a_body_ih => (a_c_ih && a_body_ih.1, a_c_ih && a_body_ih.1))
    (fun a_body a_c a_body_ih a_c_ih => (a_c_ih && a_body_ih.1, a_c_ih && a_body_ih.1))
    (fun a_cond a_step a_body a_init a_cond_ih a_step_ih a_body_ih => (a_init == .none && a_cond_ih && a_step_ih && a_body_ih.1, a_cond_ih && a_step_ih && a_body_ih.1))
    (fun a_e a_body a_e_ih a_body_ih => (a_e_ih && a_body_ih.1, a_e_ih && a_body_ih.1))
    (fun a_lo a_hi a_s a_s_ih => (a_s_ih.1, a_s_ih.1))
    (fun a_s a_s_ih => (a_s_ih.1, a_s_ih.1))
    (fun a_name a_s a_s_ih => (a_s_ih.1, a_s_ih.1))
    (fun a_name => (true, true))
    (fun a_target a_target_ih => (a_target_ih, a_target_ih))
    ((true, true))
    ((true, true))
    (fun a_e a_e_ih => (a_e_ih, a_e_ih))
    ((true, true))
    (fun a_bound a_size a_size_ih => (a_size_ih, a_size_ih))
    (fun a_name a_size a_align a_size_ih => (a_size_ih, a_size_ih))
    (fun a_names => (true, true))
    (fun a_names a_jump a_jump_ih => (a_jump_ih.1, a_jump_ih.1))
    (fun a_name => (true, true))
    (fun a_symbol a_type => (true, true))
    (fun a_info a_outputs a_inputs a_outputs_ih a_inputs_ih => (a_outputs_ih && a_inputs_ih, a_outputs_ih && a_inputs_ih))
    (fun a_directive => (true, true))
    (fun a_toList a_toList_ih => a_toList_ih)
    (fun a_toList a_toList_ih => a_toList_ih)
    (fun a_toList a_toList_ih => a_toList_ih)
    (true)
    (fun a_val a_val_ih => a_val_ih)
    (true)
    (fun a_head a_tail a_head_ih a_tail_ih => a_head_ih && a_tail_ih)
    (true)
    (fun a_head a_tail a_head_ih a_tail_ih => a_head_ih && a_tail_ih)
    ((true, true))
    (fun a_head a_tail a_head_ih a_tail_ih => (a_head_ih.1 && a_tail_ih.1, a_head_ih.2 && a_tail_ih.2)))

noncomputable def forInitsKE : Expr → Bool := forInitsKRec% Expr.rec
noncomputable def forInitsKN : ExprNode → Bool := forInitsKRec% ExprNode.rec
noncomputable def forInitsKI : InitStep → Bool := forInitsKRec% InitStep.rec
noncomputable def forInitsKS : Stmt → Bool × Bool := forInitsKRec% Stmt.rec
noncomputable def forInitsKEa : Array Expr → Bool := forInitsKRec% Expr.rec_1
noncomputable def forInitsKIa : Array InitStep → Bool := forInitsKRec% Expr.rec_2
noncomputable def forInitsKSa : Array Stmt → Bool × Bool := forInitsKRec% Expr.rec_3
noncomputable def forInitsKO : Option Expr → Bool := forInitsKRec% Expr.rec_4
noncomputable def forInitsKEs : List Expr → Bool := forInitsKRec% Expr.rec_5
noncomputable def forInitsKIs : List InitStep → Bool := forInitsKRec% Expr.rec_6
noncomputable def forInitsKSs : List Stmt → Bool × Bool := forInitsKRec% Expr.rec_7


set_option linter.unusedSimpArgs false in
theorem forInitsK_spec : ∀ s : Stmt, forInitsS s = (forInitsKS s).1 ∧ forInitsItem s = (forInitsKS s).2 :=
  @Stmt.rec (fun x => forInitsE x = forInitsKE x) (fun x => forInitsN x = forInitsKN x) (fun x => forInitsI x = forInitsKI x) (fun x => forInitsS x = (forInitsKS x).1 ∧ forInitsItem x = (forInitsKS x).2) (fun x => forInitsEs x.toList = forInitsKEa x) (fun x => forInitsIs x.toList = forInitsKIa x) (fun x => forInitsSs x.toList = (forInitsKSa x).1 ∧ forInitsBody x.toList = (forInitsKSa x).2) (fun x => forInitsO x = forInitsKO x) (fun x => forInitsEs x = forInitsKEs x) (fun x => forInitsIs x = forInitsKIs x) (fun x => forInitsSs x = (forInitsKSs x).1 ∧ forInitsBody x = (forInitsKSs x).2)
    (fun a_node a_ty a_cat a_loc a_node_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_v => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_value => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_v => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_re a_im => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_symbol => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_operand a_value a_erasedVM => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_operand a_value a_erasedVM => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_operand a_size a_size_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_bound a_size a_rest a_size_ih a_rest_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_kind a_e a_fromCast a_fenvAccess a_replaced a_e_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_op a_kind a_e a_e_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_e a_e_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_op a_kind a_lhs a_rhs a_fenvAccess a_lhs_ih a_rhs_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_op a_kind a_lhs a_rhs a_fenvAccess a_lhs_ih a_rhs_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_ptr a_idx a_elemSize a_subtract a_ptr_ih a_idx_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_lhs a_rhs a_elemSize a_lhs_ih a_rhs_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_ptr a_idx a_elemSize a_subtract a_ptr_ih a_idx_ih a_elemSize_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_lhs a_rhs a_elemSize a_lhs_ih a_rhs_ih a_elemSize_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_c a_t a_e a_c_ih a_t_ih a_e_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_e a_subscript a_e_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_e a_e_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_function a_label => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_e a_composite a_index a_e_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_e a_composite a_index a_e_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_imag a_e a_e_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_op a_kind a_lhs a_rhs a_computeType a_toCompute a_fromCompute a_fenvAccess a_lhs_ih a_rhs_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_lhs a_idx a_elemSize a_subtract a_lhs_ih a_idx_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_lhs a_ptr a_elemSize a_fromCompute a_lhs_ih a_ptr_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_pre a_inc a_lhs a_kind a_computeType a_fenvAccess a_lhs_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_pre a_inc a_lhs a_elemSize a_lhs_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_lhs a_idx a_elemSize a_subtract a_lhs_ih a_idx_ih a_elemSize_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_pre a_inc a_lhs a_elemSize a_lhs_ih a_elemSize_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_fn a_args a_fnType a_generated a_fn_ih a_args_ih => by obtain ⟨a_args⟩ := a_args; (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_b a_args a_name a_fenvAccess a_args_ih => by obtain ⟨a_args⟩ := a_args; (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_ap a_ap_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_name a_init a_init_ih => by obtain ⟨a_init⟩ := a_init; (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_locals a_body a_value a_body_ih a_value_ih => by obtain ⟨a_body⟩ := a_body; (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_obj a_order a_buffer a_obj_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_obj a_val a_order a_buffer a_obj_ih a_val_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_obj a_val a_order a_buffer a_obj_ih a_val_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_op a_obj a_val a_fetchOld a_order a_obj_ih a_val_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_obj a_expected a_desired a_weak a_success a_failure a_buffer a_writeBack a_obj_ih a_expected_ih a_desired_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_order => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_order => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_path a_value a_value_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_path => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_path a_units a_count => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_e a_e_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_name a_steps a_steps_ih => by obtain ⟨a_steps⟩ := a_steps; (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_locals a_body a_body_ih => by obtain ⟨a_body⟩ := a_body; (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_c a_t a_e a_c_ih a_t_ih a_e_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_c a_body a_c_ih a_body_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_body a_c a_body_ih a_c_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_cond a_step a_body a_init a_cond_ih a_step_ih a_body_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_e a_body a_e_ih a_body_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_lo a_hi a_s a_s_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_s a_s_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_name a_s a_s_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_name => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_target a_target_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_e a_e_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_bound a_size a_size_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_name a_size a_align a_size_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_names => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_names a_jump a_jump_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_name => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_symbol a_type => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_info a_outputs a_inputs a_outputs_ih a_inputs_ih => by obtain ⟨a_outputs⟩ := a_outputs; obtain ⟨a_inputs⟩ := a_inputs; (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_directive => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_toList a_toList_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_toList a_toList_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_toList a_toList_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_val a_val_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_head a_tail a_head_ih a_tail_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_head a_tail a_head_ih a_tail_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_head a_tail a_head_ih a_tail_ih => by (try simp only [forInitsE, forInitsN, forInitsI, forInitsS, forInitsItem, forInitsO, forInitsEs, forInitsSs, forInitsIs_cons, forInitsIs_nil, forInitsBody_cons, forInitsBody_nil] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)

/-! ## Buffer forms of the atomic operations -/

/-- `bufferFormsIs` of one initialisation step. -/
def bufferFormsI : InitStep → Bool
  | .store _ v => bufferFormsE v
  | _ => true

theorem bufferFormsIs_nil : bufferFormsIs [] = true := by simp [bufferFormsIs]

theorem bufferFormsIs_cons (h : InitStep) (t : List InitStep) :
    bufferFormsIs (h :: t) = (bufferFormsI h && bufferFormsIs t) := by
  cases h <;> simp [bufferFormsIs, bufferFormsI]

/-- An assignment of the result of a buffer form of a load or exchange: the
operand of the `(void)` conversion that `bufferFormsE` matches. -/
def isBufAssign : Expr → Bool
  | .mk (.assign _ (.mk (.atomicLoad _ _ true) _ _ _)) _ _ _ => true
  | .mk (.assign _ (.mk (.atomicExchange _ _ _ true) _ _ _)) _ _ _ => true
  | _ => false

/-- The nodes whose expressions `bufferFormsE` matches by more than their
node: a `(void)` conversion of the assignment of a buffer form, and a
buffer form of a store. `bufferFormsKE` falls back to `bufferFormsE` at
them (`bufferFormsE_of_deepN`). -/
def deepN : ExprNode → Bool
  | .conv k e _ _ _ => (k matches .toVoid) && isBufAssign e
  | .atomicStore _ _ _ b => b
  | _ => false

theorem bufferFormsE_of_deepN (n : ExprNode) (ty : QualType) (cat : ValueCat) (loc : SrcPos)
    (h : deepN n = false) : bufferFormsE (.mk n ty cat loc) = bufferFormsN n := by
  unfold bufferFormsE
  split <;> simp_all [deepN, isBufAssign]

/-- The recursor application of `bufferFormsK`: the motives and minor premises. -/
local macro "bufferFormsKRec%" r:ident : term => `(@$r
    (fun _ => Bool) (fun _ => Bool × Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool)
    (fun a_node a_ty a_cat a_loc a_node_ih => if a_node_ih.2 then bufferFormsE (.mk a_node a_ty a_cat a_loc) else a_node_ih.1)
    (fun a_v => (true, false))
    (fun a_value => (true, false))
    (fun a_v => (true, false))
    (fun a_re a_im => (true, false))
    (fun a_symbol => (true, false))
    (fun a_operand a_value a_erasedVM => (true, false))
    (fun a_operand a_value a_erasedVM => (true, false))
    (fun a_operand a_size a_size_ih => (a_size_ih, false))
    (fun a_bound a_size a_rest a_size_ih a_rest_ih => (a_size_ih && a_rest_ih, false))
    (fun a_kind a_e a_fromCast a_fenvAccess a_replaced a_e_ih => (a_e_ih, (a_kind matches .toVoid) && isBufAssign a_e))
    (fun a_op a_kind a_e a_e_ih => (a_e_ih, false))
    (fun a_e a_e_ih => (a_e_ih, false))
    (fun a_op a_kind a_lhs a_rhs a_fenvAccess a_lhs_ih a_rhs_ih => (a_lhs_ih && a_rhs_ih, false))
    (fun a_op a_kind a_lhs a_rhs a_fenvAccess a_lhs_ih a_rhs_ih => (a_lhs_ih && a_rhs_ih, false))
    (fun a_ptr a_idx a_elemSize a_subtract a_ptr_ih a_idx_ih => (a_ptr_ih && a_idx_ih, false))
    (fun a_lhs a_rhs a_elemSize a_lhs_ih a_rhs_ih => (a_lhs_ih && a_rhs_ih, false))
    (fun a_ptr a_idx a_elemSize a_subtract a_ptr_ih a_idx_ih a_elemSize_ih => (a_ptr_ih && a_idx_ih && a_elemSize_ih, false))
    (fun a_lhs a_rhs a_elemSize a_lhs_ih a_rhs_ih a_elemSize_ih => (a_lhs_ih && a_rhs_ih && a_elemSize_ih, false))
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => (a_lhs_ih && a_rhs_ih, false))
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => (a_lhs_ih && a_rhs_ih, false))
    (fun a_c a_t a_e a_c_ih a_t_ih a_e_ih => (a_c_ih && a_t_ih && a_e_ih, false))
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => (a_lhs_ih && a_rhs_ih, false))
    (fun a_e a_subscript a_e_ih => (a_e_ih, false))
    (fun a_e a_e_ih => (a_e_ih, false))
    (fun a_function a_label => (true, false))
    (fun a_e a_composite a_index a_e_ih => (a_e_ih, false))
    (fun a_e a_composite a_index a_e_ih => (a_e_ih, false))
    (fun a_imag a_e a_e_ih => (a_e_ih, false))
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => (a_lhs_ih && a_rhs_ih, false))
    (fun a_op a_kind a_lhs a_rhs a_computeType a_toCompute a_fromCompute a_fenvAccess a_lhs_ih a_rhs_ih => (a_lhs_ih && a_rhs_ih, false))
    (fun a_lhs a_idx a_elemSize a_subtract a_lhs_ih a_idx_ih => (a_lhs_ih && a_idx_ih, false))
    (fun a_lhs a_ptr a_elemSize a_fromCompute a_lhs_ih a_ptr_ih => (a_lhs_ih && a_ptr_ih, false))
    (fun a_pre a_inc a_lhs a_kind a_computeType a_fenvAccess a_lhs_ih => (a_lhs_ih, false))
    (fun a_pre a_inc a_lhs a_elemSize a_lhs_ih => (a_lhs_ih, false))
    (fun a_lhs a_idx a_elemSize a_subtract a_lhs_ih a_idx_ih a_elemSize_ih => (a_lhs_ih && a_idx_ih && a_elemSize_ih, false))
    (fun a_pre a_inc a_lhs a_elemSize a_lhs_ih a_elemSize_ih => (a_lhs_ih && a_elemSize_ih, false))
    (fun a_fn a_args a_fnType a_generated a_fn_ih a_args_ih => (a_fn_ih && a_args_ih, false))
    (fun a_b a_args a_name a_fenvAccess a_args_ih => (a_args_ih, false))
    (fun a_ap a_ap_ih => (a_ap_ih, false))
    (fun a_name a_init a_init_ih => (a_init_ih, false))
    (fun a_locals a_body a_value a_body_ih a_value_ih => (a_body_ih && a_value_ih, false))
    (fun a_obj a_order a_buffer a_obj_ih => (!a_buffer && a_obj_ih, false))
    (fun a_obj a_val a_order a_buffer a_obj_ih a_val_ih => (a_obj_ih && a_val_ih, a_buffer))
    (fun a_obj a_val a_order a_buffer a_obj_ih a_val_ih => (!a_buffer && a_obj_ih && a_val_ih, false))
    (fun a_op a_obj a_val a_fetchOld a_order a_obj_ih a_val_ih => (a_obj_ih && a_val_ih, false))
    (fun a_obj a_expected a_desired a_weak a_success a_failure a_buffer a_writeBack a_obj_ih a_expected_ih a_desired_ih => (a_obj_ih && a_expected_ih && a_desired_ih, false))
    (fun a_order => (true, false))
    (fun a_order => (true, false))
    (fun a_path a_value a_value_ih => a_value_ih)
    (fun a_path => true)
    (fun a_path a_units a_count => true)
    (fun a_e a_e_ih => a_e_ih)
    (fun a_name a_steps a_steps_ih => a_steps_ih)
    (fun a_locals a_body a_body_ih => a_body_ih)
    (fun a_c a_t a_e a_c_ih a_t_ih a_e_ih => a_c_ih && a_t_ih && a_e_ih)
    (fun a_c a_body a_c_ih a_body_ih => a_c_ih && a_body_ih)
    (fun a_body a_c a_body_ih a_c_ih => a_c_ih && a_body_ih)
    (fun a_cond a_step a_body a_init a_cond_ih a_step_ih a_body_ih => a_cond_ih && a_step_ih && a_body_ih)
    (fun a_e a_body a_e_ih a_body_ih => a_e_ih && a_body_ih)
    (fun a_lo a_hi a_s a_s_ih => a_s_ih)
    (fun a_s a_s_ih => a_s_ih)
    (fun a_name a_s a_s_ih => a_s_ih)
    (fun a_name => true)
    (fun a_target a_target_ih => a_target_ih)
    (true)
    (true)
    (fun a_e a_e_ih => a_e_ih)
    (true)
    (fun a_bound a_size a_size_ih => a_size_ih)
    (fun a_name a_size a_align a_size_ih => a_size_ih)
    (fun a_names => true)
    (fun a_names a_jump a_jump_ih => a_jump_ih)
    (fun a_name => true)
    (fun a_symbol a_type => true)
    (fun a_info a_outputs a_inputs a_outputs_ih a_inputs_ih => a_outputs_ih && a_inputs_ih)
    (fun a_directive => true)
    (fun a_toList a_toList_ih => a_toList_ih)
    (fun a_toList a_toList_ih => a_toList_ih)
    (fun a_toList a_toList_ih => a_toList_ih)
    (true)
    (fun a_val a_val_ih => a_val_ih)
    (true)
    (fun a_head a_tail a_head_ih a_tail_ih => a_head_ih && a_tail_ih)
    (true)
    (fun a_head a_tail a_head_ih a_tail_ih => a_head_ih && a_tail_ih)
    (true)
    (fun a_head a_tail a_head_ih a_tail_ih => a_head_ih && a_tail_ih))

noncomputable def bufferFormsKE : Expr → Bool := bufferFormsKRec% Expr.rec
noncomputable def bufferFormsKN : ExprNode → Bool × Bool := bufferFormsKRec% ExprNode.rec
noncomputable def bufferFormsKI : InitStep → Bool := bufferFormsKRec% InitStep.rec
noncomputable def bufferFormsKS : Stmt → Bool := bufferFormsKRec% Stmt.rec
noncomputable def bufferFormsKEa : Array Expr → Bool := bufferFormsKRec% Expr.rec_1
noncomputable def bufferFormsKIa : Array InitStep → Bool := bufferFormsKRec% Expr.rec_2
noncomputable def bufferFormsKSa : Array Stmt → Bool := bufferFormsKRec% Expr.rec_3
noncomputable def bufferFormsKO : Option Expr → Bool := bufferFormsKRec% Expr.rec_4
noncomputable def bufferFormsKEs : List Expr → Bool := bufferFormsKRec% Expr.rec_5
noncomputable def bufferFormsKIs : List InitStep → Bool := bufferFormsKRec% Expr.rec_6
noncomputable def bufferFormsKSs : List Stmt → Bool := bufferFormsKRec% Expr.rec_7

theorem bufferFormsK_mk (n : ExprNode) (ty : QualType) (cat : ValueCat) (loc : SrcPos)
    (ih : bufferFormsN n = (bufferFormsKN n).1 ∧ deepN n = (bufferFormsKN n).2) :
    bufferFormsE (.mk n ty cat loc) = bufferFormsKE (.mk n ty cat loc) := by
  show _ = if (bufferFormsKN n).2 then bufferFormsE (.mk n ty cat loc) else (bufferFormsKN n).1
  rw [← ih.1, ← ih.2]
  cases h : deepN n
  · simp [bufferFormsE_of_deepN n ty cat loc h]
  · simp

set_option linter.unusedSimpArgs false in
theorem bufferFormsK_spec : ∀ s : Stmt, bufferFormsS s = bufferFormsKS s :=
  @Stmt.rec (fun x => bufferFormsE x = bufferFormsKE x) (fun x => bufferFormsN x = (bufferFormsKN x).1 ∧ deepN x = (bufferFormsKN x).2) (fun x => bufferFormsI x = bufferFormsKI x) (fun x => bufferFormsS x = bufferFormsKS x) (fun x => bufferFormsEs x.toList = bufferFormsKEa x) (fun x => bufferFormsIs x.toList = bufferFormsKIa x) (fun x => bufferFormsSs x.toList = bufferFormsKSa x) (fun x => bufferFormsO x = bufferFormsKO x) (fun x => bufferFormsEs x = bufferFormsKEs x) (fun x => bufferFormsIs x = bufferFormsKIs x) (fun x => bufferFormsSs x = bufferFormsKSs x)
    (fun a_node a_ty a_cat a_loc a_node_ih => by exact bufferFormsK_mk a_node a_ty a_cat a_loc a_node_ih)
    (fun a_v => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_value => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_v => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_re a_im => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_symbol => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_operand a_value a_erasedVM => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_operand a_value a_erasedVM => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_operand a_size a_size_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_bound a_size a_rest a_size_ih a_rest_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_kind a_e a_fromCast a_fenvAccess a_replaced a_e_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_op a_kind a_e a_e_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_e a_e_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_op a_kind a_lhs a_rhs a_fenvAccess a_lhs_ih a_rhs_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_op a_kind a_lhs a_rhs a_fenvAccess a_lhs_ih a_rhs_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_ptr a_idx a_elemSize a_subtract a_ptr_ih a_idx_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_lhs a_rhs a_elemSize a_lhs_ih a_rhs_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_ptr a_idx a_elemSize a_subtract a_ptr_ih a_idx_ih a_elemSize_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_lhs a_rhs a_elemSize a_lhs_ih a_rhs_ih a_elemSize_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_c a_t a_e a_c_ih a_t_ih a_e_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_e a_subscript a_e_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_e a_e_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_function a_label => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_e a_composite a_index a_e_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_e a_composite a_index a_e_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_imag a_e a_e_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_op a_kind a_lhs a_rhs a_computeType a_toCompute a_fromCompute a_fenvAccess a_lhs_ih a_rhs_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_lhs a_idx a_elemSize a_subtract a_lhs_ih a_idx_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_lhs a_ptr a_elemSize a_fromCompute a_lhs_ih a_ptr_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_pre a_inc a_lhs a_kind a_computeType a_fenvAccess a_lhs_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_pre a_inc a_lhs a_elemSize a_lhs_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_lhs a_idx a_elemSize a_subtract a_lhs_ih a_idx_ih a_elemSize_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_pre a_inc a_lhs a_elemSize a_lhs_ih a_elemSize_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_fn a_args a_fnType a_generated a_fn_ih a_args_ih => by obtain ⟨a_args⟩ := a_args; (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_b a_args a_name a_fenvAccess a_args_ih => by obtain ⟨a_args⟩ := a_args; (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_ap a_ap_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_name a_init a_init_ih => by obtain ⟨a_init⟩ := a_init; (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_locals a_body a_value a_body_ih a_value_ih => by obtain ⟨a_body⟩ := a_body; (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_obj a_order a_buffer a_obj_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_obj a_val a_order a_buffer a_obj_ih a_val_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_obj a_val a_order a_buffer a_obj_ih a_val_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_op a_obj a_val a_fetchOld a_order a_obj_ih a_val_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_obj a_expected a_desired a_weak a_success a_failure a_buffer a_writeBack a_obj_ih a_expected_ih a_desired_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_order => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_order => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_path a_value a_value_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_path => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_path a_units a_count => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_e a_e_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_name a_steps a_steps_ih => by obtain ⟨a_steps⟩ := a_steps; (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_locals a_body a_body_ih => by obtain ⟨a_body⟩ := a_body; (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_c a_t a_e a_c_ih a_t_ih a_e_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_c a_body a_c_ih a_body_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_body a_c a_body_ih a_c_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_cond a_step a_body a_init a_cond_ih a_step_ih a_body_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_e a_body a_e_ih a_body_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_lo a_hi a_s a_s_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_s a_s_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_name a_s a_s_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_name => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_target a_target_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_e a_e_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_bound a_size a_size_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_name a_size a_align a_size_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_names => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_names a_jump a_jump_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_name => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_symbol a_type => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_info a_outputs a_inputs a_outputs_ih a_inputs_ih => by obtain ⟨a_outputs⟩ := a_outputs; obtain ⟨a_inputs⟩ := a_inputs; (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_directive => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_toList a_toList_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_toList a_toList_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_toList a_toList_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_val a_val_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_head a_tail a_head_ih a_tail_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_head a_tail a_head_ih a_tail_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)
    (fun a_head a_tail a_head_ih a_tail_ih => by (try simp only [bufferFormsN, bufferFormsI, bufferFormsS, bufferFormsO, bufferFormsEs, bufferFormsSs, bufferFormsIs_cons, bufferFormsIs_nil, deepN] at *) <;> (try simp only [*]) <;> first | rfl | exact ⟨rfl, rfl⟩)

/-! ## Bit-field reads

`bitFieldRead?` is by well-founded recursion, which the kernel reduces
through `WellFounded.fix` and the sizes of the expressions; `bitFieldReadKE`
is the same function with the recursors (`bitFieldReadK_spec`), which the
deciders of `NoPendingPromotion` and `IntPromotionOK` use. -/

/-- `bitFieldRead?` of the value of a statement expression. -/
def bitFieldReadO (Γ : Env) : Option Expr → Option Member
  | none => none
  | some v => bitFieldRead? Γ v

set_option hygiene false in
/-- The recursor application of `bitFieldReadK`: the motives and minor premises. -/
local macro "bitFieldReadKRec%" r:ident : term => `(@$r
    (fun _ => Option Member) (fun _ => Expr → Option Member) (fun _ => Unit) (fun _ => Unit) (fun _ => Unit) (fun _ => Unit) (fun _ => Unit) (fun _ => Option Member) (fun _ => Unit) (fun _ => Unit) (fun _ => Unit)
    (fun a_node a_ty a_cat a_loc a_node_ih => a_node_ih (.mk a_node a_ty a_cat a_loc))
    (fun a_v => fun _ => none)
    (fun a_value => fun _ => none)
    (fun a_v => fun _ => none)
    (fun a_re a_im => fun _ => none)
    (fun a_symbol => fun _ => none)
    (fun a_operand a_value a_erasedVM => fun _ => none)
    (fun a_operand a_value a_erasedVM => fun _ => none)
    (fun a_operand a_size a_size_ih => fun _ => none)
    (fun a_bound a_size a_rest a_size_ih a_rest_ih => fun _ => none)
    (fun a_kind a_e a_fromCast a_fenvAccess a_replaced a_e_ih => fun _ => match a_kind with | .lvalue => bitFieldOf? Γ a_e | _ => none)
    (fun a_op a_kind a_e a_e_ih => fun _ => none)
    (fun a_e a_e_ih => fun _ => none)
    (fun a_op a_kind a_lhs a_rhs a_fenvAccess a_lhs_ih a_rhs_ih => fun _ => none)
    (fun a_op a_kind a_lhs a_rhs a_fenvAccess a_lhs_ih a_rhs_ih => fun _ => none)
    (fun a_ptr a_idx a_elemSize a_subtract a_ptr_ih a_idx_ih => fun _ => none)
    (fun a_lhs a_rhs a_elemSize a_lhs_ih a_rhs_ih => fun _ => none)
    (fun a_ptr a_idx a_elemSize a_subtract a_ptr_ih a_idx_ih a_elemSize_ih => fun _ => none)
    (fun a_lhs a_rhs a_elemSize a_lhs_ih a_rhs_ih a_elemSize_ih => fun _ => none)
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => fun _ => none)
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => fun _ => none)
    (fun a_c a_t a_e a_c_ih a_t_ih a_e_ih => fun _ => none)
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => fun _ => a_rhs_ih)
    (fun a_e a_subscript a_e_ih => fun _ => none)
    (fun a_e a_e_ih => fun _ => none)
    (fun a_function a_label => fun _ => none)
    (fun a_e a_composite a_index a_e_ih => fun _ => none)
    (fun a_e a_composite a_index a_e_ih => fun x => if x.cat = .rvalue then bitFieldOf? Γ x else none)
    (fun a_imag a_e a_e_ih => fun _ => none)
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => fun _ => bitFieldOf? Γ a_lhs)
    (fun a_op a_kind a_lhs a_rhs a_computeType a_toCompute a_fromCompute a_fenvAccess a_lhs_ih a_rhs_ih => fun _ => bitFieldOf? Γ a_lhs)
    (fun a_lhs a_idx a_elemSize a_subtract a_lhs_ih a_idx_ih => fun _ => none)
    (fun a_lhs a_ptr a_elemSize a_fromCompute a_lhs_ih a_ptr_ih => fun _ => none)
    (fun a_pre a_inc a_lhs a_kind a_computeType a_fenvAccess a_lhs_ih => fun _ => bitFieldOf? Γ a_lhs)
    (fun a_pre a_inc a_lhs a_elemSize a_lhs_ih => fun _ => none)
    (fun a_lhs a_idx a_elemSize a_subtract a_lhs_ih a_idx_ih a_elemSize_ih => fun _ => none)
    (fun a_pre a_inc a_lhs a_elemSize a_lhs_ih a_elemSize_ih => fun _ => none)
    (fun a_fn a_args a_fnType a_generated a_fn_ih a_args_ih => fun _ => none)
    (fun a_b a_args a_name a_fenvAccess a_args_ih => fun _ => none)
    (fun a_ap a_ap_ih => fun _ => none)
    (fun a_name a_init a_init_ih => fun _ => none)
    (fun a_locals a_body a_value a_body_ih a_value_ih => fun _ => a_value_ih)
    (fun a_obj a_order a_buffer a_obj_ih => fun _ => none)
    (fun a_obj a_val a_order a_buffer a_obj_ih a_val_ih => fun _ => none)
    (fun a_obj a_val a_order a_buffer a_obj_ih a_val_ih => fun _ => none)
    (fun a_op a_obj a_val a_fetchOld a_order a_obj_ih a_val_ih => fun _ => none)
    (fun a_obj a_expected a_desired a_weak a_success a_failure a_buffer a_writeBack a_obj_ih a_expected_ih a_desired_ih => fun _ => none)
    (fun a_order => fun _ => none)
    (fun a_order => fun _ => none)
    (fun a_path a_value a_value_ih => ())
    (fun a_path => ())
    (fun a_path a_units a_count => ())
    (fun a_e a_e_ih => ())
    (fun a_name a_steps a_steps_ih => ())
    (fun a_locals a_body a_body_ih => ())
    (fun a_c a_t a_e a_c_ih a_t_ih a_e_ih => ())
    (fun a_c a_body a_c_ih a_body_ih => ())
    (fun a_body a_c a_body_ih a_c_ih => ())
    (fun a_cond a_step a_body a_init a_cond_ih a_step_ih a_body_ih => ())
    (fun a_e a_body a_e_ih a_body_ih => ())
    (fun a_lo a_hi a_s a_s_ih => ())
    (fun a_s a_s_ih => ())
    (fun a_name a_s a_s_ih => ())
    (fun a_name => ())
    (fun a_target a_target_ih => ())
    (())
    (())
    (fun a_e a_e_ih => ())
    (())
    (fun a_bound a_size a_size_ih => ())
    (fun a_name a_size a_align a_size_ih => ())
    (fun a_names => ())
    (fun a_names a_jump a_jump_ih => ())
    (fun a_name => ())
    (fun a_symbol a_type => ())
    (fun a_info a_outputs a_inputs a_outputs_ih a_inputs_ih => ())
    (fun a_directive => ())
    (fun a_toList a_toList_ih => ())
    (fun a_toList a_toList_ih => ())
    (fun a_toList a_toList_ih => ())
    (none)
    (fun a_val a_val_ih => a_val_ih)
    (())
    (fun a_head a_tail a_head_ih a_tail_ih => ())
    (())
    (fun a_head a_tail a_head_ih a_tail_ih => ())
    (())
    (fun a_head a_tail a_head_ih a_tail_ih => ()))

noncomputable def bitFieldReadKE (Γ : Env) : Expr → Option Member := bitFieldReadKRec% Expr.rec
noncomputable def bitFieldReadKN (Γ : Env) : ExprNode → Expr → Option Member := bitFieldReadKRec% ExprNode.rec
noncomputable def bitFieldReadKI (Γ : Env) : InitStep → Unit := bitFieldReadKRec% InitStep.rec
noncomputable def bitFieldReadKS (Γ : Env) : Stmt → Unit := bitFieldReadKRec% Stmt.rec
noncomputable def bitFieldReadKEa (Γ : Env) : Array Expr → Unit := bitFieldReadKRec% Expr.rec_1
noncomputable def bitFieldReadKIa (Γ : Env) : Array InitStep → Unit := bitFieldReadKRec% Expr.rec_2
noncomputable def bitFieldReadKSa (Γ : Env) : Array Stmt → Unit := bitFieldReadKRec% Expr.rec_3
noncomputable def bitFieldReadKO (Γ : Env) : Option Expr → Option Member := bitFieldReadKRec% Expr.rec_4
noncomputable def bitFieldReadKEs (Γ : Env) : List Expr → Unit := bitFieldReadKRec% Expr.rec_5
noncomputable def bitFieldReadKIs (Γ : Env) : List InitStep → Unit := bitFieldReadKRec% Expr.rec_6
noncomputable def bitFieldReadKSs (Γ : Env) : List Stmt → Unit := bitFieldReadKRec% Expr.rec_7


set_option linter.unusedSimpArgs false in
theorem bitFieldReadK_spec (Γ : Env) : ∀ s : Expr, bitFieldRead? Γ s = bitFieldReadKE Γ s :=
  @Expr.rec (fun x => bitFieldRead? Γ x = bitFieldReadKE Γ x) (fun x => ∀ ty cat loc, bitFieldRead? Γ (.mk x ty cat loc) = bitFieldReadKN Γ x (.mk x ty cat loc)) (fun x => True) (fun x => True) (fun x => True) (fun x => True) (fun x => True) (fun x => bitFieldReadO Γ x = bitFieldReadKO Γ x) (fun x => True) (fun x => True) (fun x => True)
    (fun a_node a_ty a_cat a_loc a_node_ih => by exact a_node_ih a_ty a_cat a_loc)
    (fun a_v => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_value => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_v => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_re a_im => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_symbol => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_operand a_value a_erasedVM => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_operand a_value a_erasedVM => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_operand a_size a_size_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_bound a_size a_rest a_size_ih a_rest_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_kind a_e a_fromCast a_fenvAccess a_replaced a_e_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_op a_kind a_e a_e_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_e a_e_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_op a_kind a_lhs a_rhs a_fenvAccess a_lhs_ih a_rhs_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_op a_kind a_lhs a_rhs a_fenvAccess a_lhs_ih a_rhs_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_ptr a_idx a_elemSize a_subtract a_ptr_ih a_idx_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_lhs a_rhs a_elemSize a_lhs_ih a_rhs_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_ptr a_idx a_elemSize a_subtract a_ptr_ih a_idx_ih a_elemSize_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_lhs a_rhs a_elemSize a_lhs_ih a_rhs_ih a_elemSize_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_c a_t a_e a_c_ih a_t_ih a_e_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_e a_subscript a_e_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_e a_e_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_function a_label => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_e a_composite a_index a_e_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_e a_composite a_index a_e_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_imag a_e a_e_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_op a_kind a_lhs a_rhs a_computeType a_toCompute a_fromCompute a_fenvAccess a_lhs_ih a_rhs_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_lhs a_idx a_elemSize a_subtract a_lhs_ih a_idx_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_lhs a_ptr a_elemSize a_fromCompute a_lhs_ih a_ptr_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_pre a_inc a_lhs a_kind a_computeType a_fenvAccess a_lhs_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_pre a_inc a_lhs a_elemSize a_lhs_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_lhs a_idx a_elemSize a_subtract a_lhs_ih a_idx_ih a_elemSize_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_pre a_inc a_lhs a_elemSize a_lhs_ih a_elemSize_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_fn a_args a_fnType a_generated a_fn_ih a_args_ih => by obtain ⟨a_args⟩ := a_args; first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_b a_args a_name a_fenvAccess a_args_ih => by obtain ⟨a_args⟩ := a_args; first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_ap a_ap_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_name a_init a_init_ih => by obtain ⟨a_init⟩ := a_init; first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_locals a_body a_value a_body_ih a_value_ih => by obtain ⟨a_body⟩ := a_body; intro ty cat loc; rw [bitFieldRead?]; cases a_value <;> simp only [Expr.node, bitFieldReadO] at * <;> (try simp only [*]) <;> rfl)
    (fun a_obj a_order a_buffer a_obj_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_obj a_val a_order a_buffer a_obj_ih a_val_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_obj a_val a_order a_buffer a_obj_ih a_val_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_op a_obj a_val a_fetchOld a_order a_obj_ih a_val_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_obj a_expected a_desired a_weak a_success a_failure a_buffer a_writeBack a_obj_ih a_expected_ih a_desired_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_order => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_order => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_path a_value a_value_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_path => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_path a_units a_count => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_e a_e_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_name a_steps a_steps_ih => by obtain ⟨a_steps⟩ := a_steps; first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_locals a_body a_body_ih => by obtain ⟨a_body⟩ := a_body; first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_c a_t a_e a_c_ih a_t_ih a_e_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_c a_body a_c_ih a_body_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_body a_c a_body_ih a_c_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_cond a_step a_body a_init a_cond_ih a_step_ih a_body_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_e a_body a_e_ih a_body_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_lo a_hi a_s a_s_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_s a_s_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_name a_s a_s_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_name => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_target a_target_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_e a_e_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_bound a_size a_size_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_name a_size a_align a_size_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_names => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_names a_jump a_jump_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_name => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_symbol a_type => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_info a_outputs a_inputs a_outputs_ih a_inputs_ih => by obtain ⟨a_outputs⟩ := a_outputs; obtain ⟨a_inputs⟩ := a_inputs; first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_directive => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_toList a_toList_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_toList a_toList_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_toList a_toList_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_val a_val_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_head a_tail a_head_ih a_tail_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_head a_tail a_head_ih a_tail_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))
    (fun a_head a_tail a_head_ih a_tail_ih => by first | trivial | rfl | (intro ty cat loc; rw [bitFieldRead?]; (try simp only [Expr.node, *]) <;> (try cases a_kind) <;> rfl) | (simp only [bitFieldReadO, *]; rfl))

/-! ## Type well-formedness and hidden bounds

`tyOK` and `typeBounds`, which `Common` asks of the type of every
expression, with the recursors (`tyOKK_eq`, `typeBoundsK_eq`). -/

section
variable (t : Target) (p : Program)

/-- `tyOK`, with the recursors (`tyOKK_eq`). -/
noncomputable def tyOKK : CType → Bool :=
  @CType.rec (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool)
    true (fun k => k.wf) (fun id => decide (id < p.enums.size)) (fun _ => true) (fun _ => true)
    (fun _ ih => ih) (fun _ _ ih => ih) (fun _ ih => ih)
    (fun id => decide (id < p.composites.size)) true
    (fun b sz al ih => ih && atomicTyOK t p b sz al) (fun _ _ _ ih => ih)
    (fun _ _ _ _ ihr ihp => ihr && ihp) true (fun _ _ ihh iht => ihh && iht)

/-- `qtyOK`, with the recursors. -/
noncomputable def qtyOKK : QualType → Bool :=
  @QualType.rec (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool)
    true (fun k => k.wf) (fun id => decide (id < p.enums.size)) (fun _ => true) (fun _ => true)
    (fun _ ih => ih) (fun _ _ ih => ih) (fun _ ih => ih)
    (fun id => decide (id < p.composites.size)) true
    (fun b sz al ih => ih && atomicTyOK t p b sz al) (fun _ _ _ ih => ih)
    (fun _ _ _ _ ihr ihp => ihr && ihp) true (fun _ _ ihh iht => ihh && iht)

/-- `funTyOK`, with the recursors. -/
noncomputable def funTyOKK : FunType → Bool :=
  @FunType.rec (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool)
    true (fun k => k.wf) (fun id => decide (id < p.enums.size)) (fun _ => true) (fun _ => true)
    (fun _ ih => ih) (fun _ _ ih => ih) (fun _ ih => ih)
    (fun id => decide (id < p.composites.size)) true
    (fun b sz al ih => ih && atomicTyOK t p b sz al) (fun _ _ _ ih => ih)
    (fun _ _ _ _ ihr ihp => ihr && ihp) true (fun _ _ ihh iht => ihh && iht)

/-- `qtysOK`, with the recursors. -/
noncomputable def qtysOKK : List QualType → Bool :=
  @CType.rec_1 (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool)
    true (fun k => k.wf) (fun id => decide (id < p.enums.size)) (fun _ => true) (fun _ => true)
    (fun _ ih => ih) (fun _ _ ih => ih) (fun _ ih => ih)
    (fun id => decide (id < p.composites.size)) true
    (fun b sz al ih => ih && atomicTyOK t p b sz al) (fun _ _ _ ih => ih)
    (fun _ _ _ _ ihr ihp => ihr && ihp) true (fun _ _ ihh iht => ihh && iht)

mutual
theorem tyOKK_eq : (ty : CType) → tyOKK t p ty = tyOK t p ty
  | .pointer q => by rw [tyOK, ← qtyOKK_eq q]; rfl
  | .array q _ => by rw [tyOK, ← qtyOKK_eq q]; rfl
  | .function f => by rw [tyOK, ← funTyOKK_eq f]; rfl
  | .atomic b _ _ => by rw [tyOK, ← tyOKK_eq b]; rfl
  | .void | .int _ | .enum _ | .float _ | .complex _ | .composite _ | .nullptr => by
    unfold tyOK; rfl
theorem qtyOKK_eq : (q : QualType) → qtyOKK t p q = qtyOK t p q
  | .mk ty _ _ => by rw [qtyOK, ← tyOKK_eq ty]; rfl
theorem funTyOKK_eq : (f : FunType) → funTyOKK t p f = funTyOK t p f
  | .mk r ps _ _ => by rw [funTyOK, ← qtyOKK_eq r, ← qtysOKK_eq ps]; rfl
theorem qtysOKK_eq : (qs : List QualType) → qtysOKK t p qs = qtysOK t p qs
  | [] => by rw [qtysOK]; rfl
  | q :: qs => by rw [qtysOK, ← qtyOKK_eq q, ← qtysOKK_eq qs]; rfl
end

end

@[csimp] theorem tyOKK_eq_spec : @tyOKK = @tyOK := by
  funext t p ty; exact tyOKK_eq t p ty

/-- `typeBounds`, with the recursors (`typeBoundsK_eq`). -/
noncomputable def typeBoundsK : CType → List String :=
  @CType.rec (fun _ => List String) (fun _ => List String) (fun _ => List String) (fun _ => Unit)
    [] (fun _ => []) (fun _ => []) (fun _ => []) (fun _ => [])
    (fun _ ih => ih) (fun _ n ih => match n with | .variable b => b :: ih | _ => ih)
    (fun _ ih => ih) (fun _ => []) [] (fun _ _ _ ih => ih) (fun _ _ _ ih => ih)
    (fun _ _ _ _ ihr _ => ihr) () (fun _ _ _ _ => ())

/-- `typeBounds` of a qualified type's type, with the recursors. -/
noncomputable def qtypeBoundsK : QualType → List String :=
  @QualType.rec (fun _ => List String) (fun _ => List String) (fun _ => List String) (fun _ => Unit)
    [] (fun _ => []) (fun _ => []) (fun _ => []) (fun _ => [])
    (fun _ ih => ih) (fun _ n ih => match n with | .variable b => b :: ih | _ => ih)
    (fun _ ih => ih) (fun _ => []) [] (fun _ _ _ ih => ih) (fun _ _ _ ih => ih)
    (fun _ _ _ _ ihr _ => ihr) () (fun _ _ _ _ => ())

/-- `typeBounds` of a function type's return type, with the recursors. -/
noncomputable def ftypeBoundsK : FunType → List String :=
  @FunType.rec (fun _ => List String) (fun _ => List String) (fun _ => List String) (fun _ => Unit)
    [] (fun _ => []) (fun _ => []) (fun _ => []) (fun _ => [])
    (fun _ ih => ih) (fun _ n ih => match n with | .variable b => b :: ih | _ => ih)
    (fun _ ih => ih) (fun _ => []) [] (fun _ _ _ ih => ih) (fun _ _ _ ih => ih)
    (fun _ _ _ _ ihr _ => ihr) () (fun _ _ _ _ => ())

theorem typeBoundsK_eq : (ty : CType) → typeBoundsK ty = typeBounds ty
  | .pointer (.mk e q w) => by unfold typeBounds; rw [← typeBoundsK_eq e]; rfl
  | .array (.mk e q w) n => by
    cases n <;> unfold typeBounds <;> rw [← typeBoundsK_eq e] <;> rfl
  | .function (.mk (.mk r q w) ps v pr) => by unfold typeBounds; rw [← typeBoundsK_eq r]; rfl
  | .atomic b _ _ => by unfold typeBounds; rw [← typeBoundsK_eq b]; rfl
  | .void | .int _ | .enum _ | .float _ | .complex _ | .composite _ | .nullptr => by
    unfold typeBounds; rfl

@[csimp] theorem typeBoundsK_eq_spec : @typeBoundsK = @typeBounds := by
  funext ty; exact typeBoundsK_eq ty


/-! ## The passes `checkFunction` uses -/

/-- `forInitsS`, with the recursors (`forInitsK_eq`). -/
noncomputable def forInitsK (s : Stmt) : Bool := (forInitsKS s).1

/-- `bufferFormsS`, with the recursors (`bufferFormsK_eq`). -/
noncomputable def bufferFormsK (s : Stmt) : Bool := bufferFormsKS s

/-- `bodyBinders`, with the recursors (`bodyBindersK_eq`). -/
noncomputable def bodyBindersK (s : Stmt) : List String × List String := bindersKS s ([], [])

theorem forInitsK_eq (s : Stmt) : forInitsK s = forInitsS s := (forInitsK_spec s).1.symm

theorem bufferFormsK_eq (s : Stmt) : bufferFormsK s = bufferFormsS s := (bufferFormsK_spec s).symm

theorem bodyBindersK_eq (s : Stmt) : bodyBindersK s = bodyBinders s :=
  (bindersK_spec s ([], [])).symm

/-- `bitFieldRead?`, with the recursors (`bitFieldReadK_eq`). -/
noncomputable def bitFieldReadK (Γ : Env) (x : Expr) : Option Member := bitFieldReadKE Γ x

theorem bitFieldReadK_eq (Γ : Env) (x : Expr) : bitFieldReadK Γ x = bitFieldRead? Γ x :=
  (bitFieldReadK_spec Γ x).symm

@[csimp] theorem bitFieldReadK_eq_spec : @bitFieldReadK = @bitFieldRead? := by
  funext Γ x; exact bitFieldReadK_eq Γ x

@[csimp] theorem forInitsK_eq_spec : @forInitsK = @forInitsS := funext forInitsK_eq
@[csimp] theorem bufferFormsK_eq_spec : @bufferFormsK = @bufferFormsS := funext bufferFormsK_eq
@[csimp] theorem bodyBindersK_eq_spec : @bodyBindersK = @bodyBinders := funext bodyBindersK_eq

end LeanCFrontend.Check
