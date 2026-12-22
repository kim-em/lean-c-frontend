/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Check.EraseEnums.Types

/-!
# Erasing enumerated types: the shape of terms (issue #374)

Erasure changes only types, so every function of `WellTyped` that reads
the shape of an expression or statement but none of its types gives the
same result on the erasure: the names, binders, labels and `case` labels
of a body, the `for` clauses and buffer forms, the locals an expression
refers to, and so on. Each family is proved at once for all the mutually
inductive types of terms, by their recursor (`Expr.rec`).
-/

set_option linter.unusedSimpArgs false

namespace LeanCFrontend.Check

open LeanCFrontend.Ast

section
variable {es : Array EnumInfo}

/-! ### Erasure of terms, by constructor -/

@[simp] theorem Expr.eraseEnums_mk (n : ExprNode) (T : QualType) (c : ValueCat) (l : SrcPos) :
    (Expr.mk n T c l).eraseEnums es = .mk (n.eraseEnums es) (T.eraseEnums es) c l := rfl
@[simp] theorem Expr.eraseEnums_ty (e : Expr) : (e.eraseEnums es).ty = e.ty.eraseEnums es := by cases e; rfl
@[simp] theorem Expr.eraseEnums_cat (e : Expr) : (e.eraseEnums es).cat = e.cat := by cases e; rfl
@[simp] theorem Expr.eraseEnums_loc (e : Expr) : (e.eraseEnums es).loc = e.loc := by cases e; rfl
@[simp] theorem Expr.eraseEnums_node (e : Expr) : (e.eraseEnums es).node = e.node.eraseEnums es := by
  cases e; rfl

@[simp] theorem Expr.eraseEnumsList_eq (l : List Expr) : Expr.eraseEnumsList es l = l.map (Expr.eraseEnums es) := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [Expr.eraseEnumsList, ih]
@[simp] theorem Expr.eraseEnumsO_eq (o : Option Expr) : Expr.eraseEnumsO es o = o.map (Expr.eraseEnums es) := by
  cases o <;> rfl
@[simp] theorem InitStep.eraseEnumsList_eq (l : List InitStep) :
    InitStep.eraseEnumsList es l = l.map (InitStep.eraseEnums es) := by
  induction l with
  | nil => rfl
  | cons s l ih => simp [InitStep.eraseEnumsList, ih]
@[simp] theorem Stmt.eraseEnumsList_eq (l : List Stmt) : Stmt.eraseEnumsList es l = l.map (Stmt.eraseEnums es) := by
  induction l with
  | nil => rfl
  | cons s l ih => simp [Stmt.eraseEnumsList, ih]

@[simp] theorem ExprNode.eraseEnums_call (f : Expr) (args : Array Expr) (ft : FunType) (g : Bool) :
    (ExprNode.call f args ft g).eraseEnums es =
      .call (f.eraseEnums es) (args.map (Expr.eraseEnums es)) (ft.eraseEnums es) g := by
  cases args; simp [ExprNode.eraseEnums]
@[simp] theorem ExprNode.eraseEnums_builtin (b : Builtin) (args : Array Expr) (n : String) (fe : Bool) :
    (ExprNode.builtin b args n fe).eraseEnums es = .builtin b (args.map (Expr.eraseEnums es)) n fe := by
  cases args; simp [ExprNode.eraseEnums]
@[simp] theorem ExprNode.eraseEnums_compoundLit (n : String) (steps : Array InitStep) :
    (ExprNode.compoundLit n steps).eraseEnums es = .compoundLit n (steps.map (InitStep.eraseEnums es)) := by
  cases steps; simp [ExprNode.eraseEnums]
@[simp] theorem ExprNode.eraseEnums_stmtExpr (ls : Array String) (body : Array Stmt) (v : Option Expr) :
    (ExprNode.stmtExpr ls body v).eraseEnums es =
      .stmtExpr ls (body.map (Stmt.eraseEnums es)) (v.map (Expr.eraseEnums es)) := by
  cases body; simp [ExprNode.eraseEnums]
@[simp] theorem Stmt.eraseEnums_init (n : String) (steps : Array InitStep) :
    (Stmt.init n steps).eraseEnums es = .init n (steps.map (InitStep.eraseEnums es)) := by
  cases steps; simp [Stmt.eraseEnums]
@[simp] theorem Stmt.eraseEnums_block (ls : Array String) (body : Array Stmt) :
    (Stmt.block ls body).eraseEnums es = .block ls (body.map (Stmt.eraseEnums es)) := by
  cases body; simp [Stmt.eraseEnums]
@[simp] theorem Stmt.eraseEnums_asm (a : AsmInfo) (outs ins : Array Expr) :
    (Stmt.asm a outs ins).eraseEnums es = .asm a (outs.map (Expr.eraseEnums es)) (ins.map (Expr.eraseEnums es)) := by
  cases outs; cases ins; simp [Stmt.eraseEnums]

@[simp] theorem ExprNode.eraseEnums_var : (ExprNode.var v).eraseEnums es = .var v := rfl
@[simp] theorem ExprNode.eraseEnums_intConst : (ExprNode.intConst v).eraseEnums es = .intConst v := rfl
@[simp] theorem ExprNode.eraseEnums_floatConst : (ExprNode.floatConst v).eraseEnums es = .floatConst v := rfl
@[simp] theorem ExprNode.eraseEnums_complexConst : (ExprNode.complexConst re im).eraseEnums es = .complexConst re im := rfl
@[simp] theorem ExprNode.eraseEnums_stringLit : (ExprNode.stringLit s).eraseEnums es = .stringLit s := rfl
@[simp] theorem ExprNode.eraseEnums_sizeofType : (ExprNode.sizeofType A v m).eraseEnums es = .sizeofType (A.eraseEnums es) v m := rfl
@[simp] theorem ExprNode.eraseEnums_alignofType : (ExprNode.alignofType A v m).eraseEnums es = .alignofType (A.eraseEnums es) v m := rfl
@[simp] theorem ExprNode.eraseEnums_vlaSizeof : (ExprNode.vlaSizeof A sz).eraseEnums es = .vlaSizeof (A.eraseEnums es) (Expr.eraseEnums es sz) := rfl
@[simp] theorem ExprNode.eraseEnums_vlaBoundExpr : (ExprNode.vlaBoundExpr b sz rest).eraseEnums es = .vlaBoundExpr b (Expr.eraseEnums es sz) (Expr.eraseEnums es rest) := rfl
@[simp] theorem ExprNode.eraseEnums_conv : (ExprNode.conv k x fc fe rp).eraseEnums es = .conv k (Expr.eraseEnums es x) fc fe rp := rfl
@[simp] theorem ExprNode.eraseEnums_unary : (ExprNode.unary op k x).eraseEnums es = .unary op k (Expr.eraseEnums es x) := rfl
@[simp] theorem ExprNode.eraseEnums_logNot : (ExprNode.logNot x).eraseEnums es = .logNot (Expr.eraseEnums es x) := rfl
@[simp] theorem ExprNode.eraseEnums_arith : (ExprNode.arith op k a b fe).eraseEnums es = .arith op k (Expr.eraseEnums es a) (Expr.eraseEnums es b) fe := rfl
@[simp] theorem ExprNode.eraseEnums_cmp : (ExprNode.cmp op k a b fe).eraseEnums es = .cmp op k (Expr.eraseEnums es a) (Expr.eraseEnums es b) fe := rfl
@[simp] theorem ExprNode.eraseEnums_ptrAdd : (ExprNode.ptrAdd a b sz sub).eraseEnums es = .ptrAdd (Expr.eraseEnums es a) (Expr.eraseEnums es b) sz sub := rfl
@[simp] theorem ExprNode.eraseEnums_ptrDiff : (ExprNode.ptrDiff a b sz).eraseEnums es = .ptrDiff (Expr.eraseEnums es a) (Expr.eraseEnums es b) sz := rfl
@[simp] theorem ExprNode.eraseEnums_vmPtrAdd : (ExprNode.vmPtrAdd a b sz sub).eraseEnums es = .vmPtrAdd (Expr.eraseEnums es a) (Expr.eraseEnums es b) (Expr.eraseEnums es sz) sub := rfl
@[simp] theorem ExprNode.eraseEnums_vmPtrDiff : (ExprNode.vmPtrDiff a b sz).eraseEnums es = .vmPtrDiff (Expr.eraseEnums es a) (Expr.eraseEnums es b) (Expr.eraseEnums es sz) := rfl
@[simp] theorem ExprNode.eraseEnums_logAnd : (ExprNode.logAnd a b).eraseEnums es = .logAnd (Expr.eraseEnums es a) (Expr.eraseEnums es b) := rfl
@[simp] theorem ExprNode.eraseEnums_logOr : (ExprNode.logOr a b).eraseEnums es = .logOr (Expr.eraseEnums es a) (Expr.eraseEnums es b) := rfl
@[simp] theorem ExprNode.eraseEnums_cond : (ExprNode.cond c a b).eraseEnums es = .cond (Expr.eraseEnums es c) (Expr.eraseEnums es a) (Expr.eraseEnums es b) := rfl
@[simp] theorem ExprNode.eraseEnums_comma : (ExprNode.comma a b).eraseEnums es = .comma (Expr.eraseEnums es a) (Expr.eraseEnums es b) := rfl
@[simp] theorem ExprNode.eraseEnums_deref : (ExprNode.deref x sub).eraseEnums es = .deref (Expr.eraseEnums es x) sub := rfl
@[simp] theorem ExprNode.eraseEnums_addrOf : (ExprNode.addrOf x).eraseEnums es = .addrOf (Expr.eraseEnums es x) := rfl
@[simp] theorem ExprNode.eraseEnums_labelAddr : (ExprNode.labelAddr f l).eraseEnums es = .labelAddr f l := rfl
@[simp] theorem ExprNode.eraseEnums_member : (ExprNode.member x c i).eraseEnums es = .member (Expr.eraseEnums es x) c i := rfl
@[simp] theorem ExprNode.eraseEnums_bitField : (ExprNode.bitField x c i).eraseEnums es = .bitField (Expr.eraseEnums es x) c i := rfl
@[simp] theorem ExprNode.eraseEnums_complexPart : (ExprNode.complexPart im x).eraseEnums es = .complexPart im (Expr.eraseEnums es x) := rfl
@[simp] theorem ExprNode.eraseEnums_assign : (ExprNode.assign a b).eraseEnums es = .assign (Expr.eraseEnums es a) (Expr.eraseEnums es b) := rfl
@[simp] theorem ExprNode.eraseEnums_compoundAssign : (ExprNode.compoundAssign op k a b ct toC fromC fe).eraseEnums es = .compoundAssign op k (Expr.eraseEnums es a) (Expr.eraseEnums es b) (ct.eraseEnums es) toC fromC fe := rfl
@[simp] theorem ExprNode.eraseEnums_ptrCompoundAssign : (ExprNode.ptrCompoundAssign a b sz sub).eraseEnums es = .ptrCompoundAssign (Expr.eraseEnums es a) (Expr.eraseEnums es b) sz sub := rfl
@[simp] theorem ExprNode.eraseEnums_intPtrAddAssign : (ExprNode.intPtrAddAssign a b sz fromC).eraseEnums es = .intPtrAddAssign (Expr.eraseEnums es a) (Expr.eraseEnums es b) sz fromC := rfl
@[simp] theorem ExprNode.eraseEnums_incDec : (ExprNode.incDec pre inc x k ct fe).eraseEnums es = .incDec pre inc (Expr.eraseEnums es x) k (ct.eraseEnums es) fe := rfl
@[simp] theorem ExprNode.eraseEnums_ptrIncDec : (ExprNode.ptrIncDec pre inc x sz).eraseEnums es = .ptrIncDec pre inc (Expr.eraseEnums es x) sz := rfl
@[simp] theorem ExprNode.eraseEnums_vmPtrCompoundAssign : (ExprNode.vmPtrCompoundAssign a b sz sub).eraseEnums es = .vmPtrCompoundAssign (Expr.eraseEnums es a) (Expr.eraseEnums es b) (Expr.eraseEnums es sz) sub := rfl
@[simp] theorem ExprNode.eraseEnums_vmPtrIncDec : (ExprNode.vmPtrIncDec pre inc a sz).eraseEnums es = .vmPtrIncDec pre inc (Expr.eraseEnums es a) (Expr.eraseEnums es sz) := rfl
@[simp] theorem ExprNode.eraseEnums_vaArg : (ExprNode.vaArg x).eraseEnums es = .vaArg (Expr.eraseEnums es x) := rfl
@[simp] theorem ExprNode.eraseEnums_atomicLoad : (ExprNode.atomicLoad x o buf).eraseEnums es = .atomicLoad (Expr.eraseEnums es x) o buf := rfl
@[simp] theorem ExprNode.eraseEnums_atomicStore : (ExprNode.atomicStore x v o buf).eraseEnums es = .atomicStore (Expr.eraseEnums es x) (Expr.eraseEnums es v) o buf := rfl
@[simp] theorem ExprNode.eraseEnums_atomicExchange : (ExprNode.atomicExchange x v o buf).eraseEnums es = .atomicExchange (Expr.eraseEnums es x) (Expr.eraseEnums es v) o buf := rfl
@[simp] theorem ExprNode.eraseEnums_atomicRMW : (ExprNode.atomicRMW op x v old o).eraseEnums es = .atomicRMW (op.eraseEnums es) (Expr.eraseEnums es x) (Expr.eraseEnums es v) old o := rfl
@[simp] theorem ExprNode.eraseEnums_atomicCompareExchange : (ExprNode.atomicCompareExchange x e d weak s f buf wb).eraseEnums es = .atomicCompareExchange (Expr.eraseEnums es x) (Expr.eraseEnums es e) (Expr.eraseEnums es d) weak s f buf wb := rfl
@[simp] theorem ExprNode.eraseEnums_atomicFence : (ExprNode.atomicFence o).eraseEnums es = .atomicFence o := rfl
@[simp] theorem ExprNode.eraseEnums_atomicSignalFence : (ExprNode.atomicSignalFence o).eraseEnums es = .atomicSignalFence o := rfl
@[simp] theorem Stmt.eraseEnums_expr : (Stmt.expr e).eraseEnums es = .expr (Expr.eraseEnums es e) := rfl
@[simp] theorem Stmt.eraseEnums_ite : (Stmt.ite c a b).eraseEnums es = .ite (Expr.eraseEnums es c) (Stmt.eraseEnums es a) (Stmt.eraseEnums es b) := rfl
@[simp] theorem Stmt.eraseEnums_while : (Stmt.while c s).eraseEnums es = .while (Expr.eraseEnums es c) (Stmt.eraseEnums es s) := rfl
@[simp] theorem Stmt.eraseEnums_doWhile : (Stmt.doWhile s c).eraseEnums es = .doWhile (Stmt.eraseEnums es s) (Expr.eraseEnums es c) := rfl
@[simp] theorem Stmt.eraseEnums_for : (Stmt.«for» c step s init).eraseEnums es = .for (c.map (Expr.eraseEnums es)) (step.map (Expr.eraseEnums es)) (Stmt.eraseEnums es s) init := by cases c <;> cases step <;> rfl
@[simp] theorem Stmt.eraseEnums_switch : (Stmt.switch e s).eraseEnums es = .switch (Expr.eraseEnums es e) (Stmt.eraseEnums es s) := rfl
@[simp] theorem Stmt.eraseEnums_case : (Stmt.case lo hi s).eraseEnums es = .case lo hi (Stmt.eraseEnums es s) := rfl
@[simp] theorem Stmt.eraseEnums_default : (Stmt.default s).eraseEnums es = .default (Stmt.eraseEnums es s) := rfl
@[simp] theorem Stmt.eraseEnums_label : (Stmt.label n s).eraseEnums es = .label n (Stmt.eraseEnums es s) := rfl
@[simp] theorem Stmt.eraseEnums_goto : (Stmt.goto n).eraseEnums es = .goto n := rfl
@[simp] theorem Stmt.eraseEnums_computedGoto : (Stmt.computedGoto e).eraseEnums es = .computedGoto (Expr.eraseEnums es e) := rfl
@[simp] theorem Stmt.eraseEnums_break : (Stmt.«break»).eraseEnums es = .break := rfl
@[simp] theorem Stmt.eraseEnums_continue : (Stmt.«continue»).eraseEnums es = .continue := rfl
@[simp] theorem Stmt.eraseEnums_ret : (Stmt.ret e).eraseEnums es = .ret (e.map (Expr.eraseEnums es)) := by cases e <;> rfl
@[simp] theorem Stmt.eraseEnums_null : (Stmt.null).eraseEnums es = .null := rfl
@[simp] theorem Stmt.eraseEnums_vlaBound : (Stmt.vlaBound b e).eraseEnums es = .vlaBound b (Expr.eraseEnums es e) := rfl
@[simp] theorem Stmt.eraseEnums_vlaAlloc : (Stmt.vlaAlloc x e al).eraseEnums es = .vlaAlloc x (Expr.eraseEnums es e) al := rfl
@[simp] theorem Stmt.eraseEnums_vlaFree : (Stmt.vlaFree names).eraseEnums es = .vlaFree names := rfl
@[simp] theorem Stmt.eraseEnums_vlaExit : (Stmt.vlaExit names j).eraseEnums es = .vlaExit names (Stmt.eraseEnums es j) := rfl
@[simp] theorem Stmt.eraseEnums_vmDecl : (Stmt.vmDecl x).eraseEnums es = .vmDecl x := rfl
@[simp] theorem Stmt.eraseEnums_vmStatic : (Stmt.vmStatic x T).eraseEnums es = .vmStatic x (T.eraseEnums es) := rfl
@[simp] theorem Stmt.eraseEnums_pragma : (Stmt.pragma d).eraseEnums es = .pragma d := rfl
@[simp] theorem InitStep.eraseEnums_store : (InitStep.store path v).eraseEnums es = .store path (Expr.eraseEnums es v) := rfl
@[simp] theorem InitStep.eraseEnums_zero : (InitStep.zero path).eraseEnums es = .zero path := rfl
@[simp] theorem InitStep.eraseEnums_string : (InitStep.string path units count).eraseEnums es = .string path units count := rfl
@[simp] theorem AtomicRMWOp.eraseEnums_arith : (AtomicRMWOp.arith op k ct toC fromC fe).eraseEnums es = .arith op k (ct.eraseEnums es) toC fromC fe := rfl
@[simp] theorem AtomicRMWOp.eraseEnums_nand : (AtomicRMWOp.nand k ct toC fromC).eraseEnums es = .nand k (ct.eraseEnums es) toC fromC := rfl
@[simp] theorem AtomicRMWOp.eraseEnums_ptrAdd : (AtomicRMWOp.ptrAdd sz sub addr).eraseEnums es = .ptrAdd sz sub addr := rfl
@[simp] theorem AtomicRMWOp.eraseEnums_intPtrAdd : (AtomicRMWOp.intPtrAdd sz fromC).eraseEnums es = .intPtrAdd sz fromC := rfl

@[simp] theorem Expr.mk_node (n : ExprNode) (T : QualType) (c : ValueCat) (l : SrcPos) : (Expr.mk n T c l).node = n := rfl
@[simp] theorem Expr.mk_ty (n : ExprNode) (T : QualType) (c : ValueCat) (l : SrcPos) : (Expr.mk n T c l).ty = T := rfl
@[simp] theorem Expr.mk_cat (n : ExprNode) (T : QualType) (c : ValueCat) (l : SrcPos) : (Expr.mk n T c l).cat = c := rfl
@[simp] theorem QualType.mk_ty (t : CType) (q : Quals) (w : Option String) : (QualType.mk t q w).ty = t := rfl
@[simp] theorem QualType.mk_quals (t : CType) (q : Quals) (w : Option String) : (QualType.mk t q w).quals = q := rfl

@[simp] theorem Array.all_attach_val {α : Type} (a : Array α) (g : α → Bool) : (a.attach.all fun x => g x.1) = a.all g := by
  rw [Bool.eq_iff_iff, Array.all_eq_true', Array.all_eq_true']
  constructor
  · intro h x hx; exact h ⟨x, hx⟩ (Array.mem_attach _ _)
  · intro h x _; exact h x.1 x.2
theorem Array.all_map_congr {α β : Type} (a : Array α) (f : α → β) (g : β → Bool) (g' : α → Bool)
    (h : ∀ x ∈ a, g (f x) = g' x) : (a.map f).all g = a.all g' := by
  rw [Bool.eq_iff_iff, Array.all_eq_true', Array.all_eq_true']
  simp only [Array.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨fun h' x hx => (h x hx) ▸ h' x hx, fun h' x hx => (h x hx).symm ▸ h' x hx⟩


/-! ### Inverting erasure, by constructor -/

@[simp] theorem Expr.eraseEnums_eq_mk {e : Expr} : e.eraseEnums es = .mk n T c l ↔
    ∃ n₀ T₀, e = .mk n₀ T₀ c l ∧ n₀.eraseEnums es = n ∧ T₀.eraseEnums es = T := by
  cases e; simp [and_assoc, and_comm, and_left_comm]

@[simp] theorem Array.mk_map_toList {α β : Type} (f : α → β) (a : Array α) :
    ({ toList := a.toList.map f } : Array β) = a.map f := by cases a; simp

section
variable {nd : ExprNode} {st : Stmt} {si : InitStep}
@[simp] theorem ExprNode.eraseEnums_eq_var : nd.eraseEnums es = .var v ↔ nd = .var v := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_intConst : nd.eraseEnums es = .intConst v ↔ nd = .intConst v := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_floatConst : nd.eraseEnums es = .floatConst v ↔ nd = .floatConst v := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_complexConst : nd.eraseEnums es = .complexConst re im ↔ nd = .complexConst re im := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_stringLit : nd.eraseEnums es = .stringLit s ↔ nd = .stringLit s := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_sizeofType : nd.eraseEnums es = .sizeofType A v m ↔ ∃ A₀, nd = .sizeofType A₀ v m ∧ A₀.eraseEnums es = A := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_alignofType : nd.eraseEnums es = .alignofType A v m ↔ ∃ A₀, nd = .alignofType A₀ v m ∧ A₀.eraseEnums es = A := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_vlaSizeof : nd.eraseEnums es = .vlaSizeof A sz ↔ ∃ A₀ sz₀, nd = .vlaSizeof A₀ sz₀ ∧ A₀.eraseEnums es = A ∧ sz₀.eraseEnums es = sz := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_vlaBoundExpr : nd.eraseEnums es = .vlaBoundExpr b sz rest ↔ ∃ sz₀ rest₀, nd = .vlaBoundExpr b sz₀ rest₀ ∧ sz₀.eraseEnums es = sz ∧ rest₀.eraseEnums es = rest := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_conv : nd.eraseEnums es = .conv k x fc fe rp ↔ ∃ x₀, nd = .conv k x₀ fc fe rp ∧ x₀.eraseEnums es = x := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_unary : nd.eraseEnums es = .unary op k x ↔ ∃ x₀, nd = .unary op k x₀ ∧ x₀.eraseEnums es = x := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_logNot : nd.eraseEnums es = .logNot x ↔ ∃ x₀, nd = .logNot x₀ ∧ x₀.eraseEnums es = x := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_arith : nd.eraseEnums es = .arith op k a b fe ↔ ∃ a₀ b₀, nd = .arith op k a₀ b₀ fe ∧ a₀.eraseEnums es = a ∧ b₀.eraseEnums es = b := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_cmp : nd.eraseEnums es = .cmp op k a b fe ↔ ∃ a₀ b₀, nd = .cmp op k a₀ b₀ fe ∧ a₀.eraseEnums es = a ∧ b₀.eraseEnums es = b := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_ptrAdd : nd.eraseEnums es = .ptrAdd a b sz sub ↔ ∃ a₀ b₀, nd = .ptrAdd a₀ b₀ sz sub ∧ a₀.eraseEnums es = a ∧ b₀.eraseEnums es = b := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_ptrDiff : nd.eraseEnums es = .ptrDiff a b sz ↔ ∃ a₀ b₀, nd = .ptrDiff a₀ b₀ sz ∧ a₀.eraseEnums es = a ∧ b₀.eraseEnums es = b := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_vmPtrAdd : nd.eraseEnums es = .vmPtrAdd a b sz sub ↔ ∃ a₀ b₀ sz₀, nd = .vmPtrAdd a₀ b₀ sz₀ sub ∧ a₀.eraseEnums es = a ∧ b₀.eraseEnums es = b ∧ sz₀.eraseEnums es = sz := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_vmPtrDiff : nd.eraseEnums es = .vmPtrDiff a b sz ↔ ∃ a₀ b₀ sz₀, nd = .vmPtrDiff a₀ b₀ sz₀ ∧ a₀.eraseEnums es = a ∧ b₀.eraseEnums es = b ∧ sz₀.eraseEnums es = sz := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_logAnd : nd.eraseEnums es = .logAnd a b ↔ ∃ a₀ b₀, nd = .logAnd a₀ b₀ ∧ a₀.eraseEnums es = a ∧ b₀.eraseEnums es = b := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_logOr : nd.eraseEnums es = .logOr a b ↔ ∃ a₀ b₀, nd = .logOr a₀ b₀ ∧ a₀.eraseEnums es = a ∧ b₀.eraseEnums es = b := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_cond : nd.eraseEnums es = .cond c a b ↔ ∃ c₀ a₀ b₀, nd = .cond c₀ a₀ b₀ ∧ c₀.eraseEnums es = c ∧ a₀.eraseEnums es = a ∧ b₀.eraseEnums es = b := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_comma : nd.eraseEnums es = .comma a b ↔ ∃ a₀ b₀, nd = .comma a₀ b₀ ∧ a₀.eraseEnums es = a ∧ b₀.eraseEnums es = b := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_deref : nd.eraseEnums es = .deref x sub ↔ ∃ x₀, nd = .deref x₀ sub ∧ x₀.eraseEnums es = x := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_addrOf : nd.eraseEnums es = .addrOf x ↔ ∃ x₀, nd = .addrOf x₀ ∧ x₀.eraseEnums es = x := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_labelAddr : nd.eraseEnums es = .labelAddr f l ↔ nd = .labelAddr f l := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_member : nd.eraseEnums es = .member x c i ↔ ∃ x₀, nd = .member x₀ c i ∧ x₀.eraseEnums es = x := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_bitField : nd.eraseEnums es = .bitField x c i ↔ ∃ x₀, nd = .bitField x₀ c i ∧ x₀.eraseEnums es = x := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_complexPart : nd.eraseEnums es = .complexPart im x ↔ ∃ x₀, nd = .complexPart im x₀ ∧ x₀.eraseEnums es = x := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_assign : nd.eraseEnums es = .assign a b ↔ ∃ a₀ b₀, nd = .assign a₀ b₀ ∧ a₀.eraseEnums es = a ∧ b₀.eraseEnums es = b := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_compoundAssign : nd.eraseEnums es = .compoundAssign op k a b ct toC fromC fe ↔ ∃ a₀ b₀ ct₀, nd = .compoundAssign op k a₀ b₀ ct₀ toC fromC fe ∧ a₀.eraseEnums es = a ∧ b₀.eraseEnums es = b ∧ ct₀.eraseEnums es = ct := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_ptrCompoundAssign : nd.eraseEnums es = .ptrCompoundAssign a b sz sub ↔ ∃ a₀ b₀, nd = .ptrCompoundAssign a₀ b₀ sz sub ∧ a₀.eraseEnums es = a ∧ b₀.eraseEnums es = b := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_intPtrAddAssign : nd.eraseEnums es = .intPtrAddAssign a b sz fromC ↔ ∃ a₀ b₀, nd = .intPtrAddAssign a₀ b₀ sz fromC ∧ a₀.eraseEnums es = a ∧ b₀.eraseEnums es = b := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_incDec : nd.eraseEnums es = .incDec pre inc x k ct fe ↔ ∃ x₀ ct₀, nd = .incDec pre inc x₀ k ct₀ fe ∧ x₀.eraseEnums es = x ∧ ct₀.eraseEnums es = ct := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_ptrIncDec : nd.eraseEnums es = .ptrIncDec pre inc x sz ↔ ∃ x₀, nd = .ptrIncDec pre inc x₀ sz ∧ x₀.eraseEnums es = x := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_vmPtrCompoundAssign : nd.eraseEnums es = .vmPtrCompoundAssign a b sz sub ↔ ∃ a₀ b₀ sz₀, nd = .vmPtrCompoundAssign a₀ b₀ sz₀ sub ∧ a₀.eraseEnums es = a ∧ b₀.eraseEnums es = b ∧ sz₀.eraseEnums es = sz := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_vmPtrIncDec : nd.eraseEnums es = .vmPtrIncDec pre inc a sz ↔ ∃ a₀ sz₀, nd = .vmPtrIncDec pre inc a₀ sz₀ ∧ a₀.eraseEnums es = a ∧ sz₀.eraseEnums es = sz := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_call : nd.eraseEnums es = .call f args ft g ↔ ∃ f₀ args₀ ft₀, nd = .call f₀ args₀ ft₀ g ∧ f₀.eraseEnums es = f ∧ args₀.map (Expr.eraseEnums es) = args ∧ ft₀.eraseEnums es = ft := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_builtin : nd.eraseEnums es = .builtin b args name fe ↔ ∃ args₀, nd = .builtin b args₀ name fe ∧ args₀.map (Expr.eraseEnums es) = args := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_vaArg : nd.eraseEnums es = .vaArg x ↔ ∃ x₀, nd = .vaArg x₀ ∧ x₀.eraseEnums es = x := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_compoundLit : nd.eraseEnums es = .compoundLit n steps ↔ ∃ steps₀, nd = .compoundLit n steps₀ ∧ steps₀.map (InitStep.eraseEnums es) = steps := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_stmtExpr : nd.eraseEnums es = .stmtExpr locals body v ↔ ∃ body₀ v₀, nd = .stmtExpr locals body₀ v₀ ∧ body₀.map (Stmt.eraseEnums es) = body ∧ v₀.map (Expr.eraseEnums es) = v := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_atomicLoad : nd.eraseEnums es = .atomicLoad x o buf ↔ ∃ x₀, nd = .atomicLoad x₀ o buf ∧ x₀.eraseEnums es = x := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_atomicStore : nd.eraseEnums es = .atomicStore x v o buf ↔ ∃ x₀ v₀, nd = .atomicStore x₀ v₀ o buf ∧ x₀.eraseEnums es = x ∧ v₀.eraseEnums es = v := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_atomicExchange : nd.eraseEnums es = .atomicExchange x v o buf ↔ ∃ x₀ v₀, nd = .atomicExchange x₀ v₀ o buf ∧ x₀.eraseEnums es = x ∧ v₀.eraseEnums es = v := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_atomicRMW : nd.eraseEnums es = .atomicRMW op x v old o ↔ ∃ op₀ x₀ v₀, nd = .atomicRMW op₀ x₀ v₀ old o ∧ op₀.eraseEnums es = op ∧ x₀.eraseEnums es = x ∧ v₀.eraseEnums es = v := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_atomicCompareExchange : nd.eraseEnums es = .atomicCompareExchange x e d weak s f buf wb ↔ ∃ x₀ e₀ d₀, nd = .atomicCompareExchange x₀ e₀ d₀ weak s f buf wb ∧ x₀.eraseEnums es = x ∧ e₀.eraseEnums es = e ∧ d₀.eraseEnums es = d := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_atomicFence : nd.eraseEnums es = .atomicFence o ↔ nd = .atomicFence o := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem ExprNode.eraseEnums_eq_atomicSignalFence : nd.eraseEnums es = .atomicSignalFence o ↔ nd = .atomicSignalFence o := by
  cases nd <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem Stmt.eraseEnums_eq_expr : st.eraseEnums es = .expr e ↔ ∃ e₀, st = .expr e₀ ∧ e₀.eraseEnums es = e := by
  cases st <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem Stmt.eraseEnums_eq_init : st.eraseEnums es = .init n steps ↔ ∃ steps₀, st = .init n steps₀ ∧ steps₀.map (InitStep.eraseEnums es) = steps := by
  cases st <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem Stmt.eraseEnums_eq_block : st.eraseEnums es = .block locals body ↔ ∃ body₀, st = .block locals body₀ ∧ body₀.map (Stmt.eraseEnums es) = body := by
  cases st <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem Stmt.eraseEnums_eq_ite : st.eraseEnums es = .ite c a b ↔ ∃ c₀ a₀ b₀, st = .ite c₀ a₀ b₀ ∧ c₀.eraseEnums es = c ∧ a₀.eraseEnums es = a ∧ b₀.eraseEnums es = b := by
  cases st <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem Stmt.eraseEnums_eq_while : st.eraseEnums es = .while c s ↔ ∃ c₀ s₀, st = .while c₀ s₀ ∧ c₀.eraseEnums es = c ∧ s₀.eraseEnums es = s := by
  cases st <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem Stmt.eraseEnums_eq_doWhile : st.eraseEnums es = .doWhile s c ↔ ∃ s₀ c₀, st = .doWhile s₀ c₀ ∧ s₀.eraseEnums es = s ∧ c₀.eraseEnums es = c := by
  cases st <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem Stmt.eraseEnums_eq_for : st.eraseEnums es = .for c step s init ↔ ∃ c₀ step₀ s₀, st = .for c₀ step₀ s₀ init ∧ c₀.map (Expr.eraseEnums es) = c ∧ step₀.map (Expr.eraseEnums es) = step ∧ s₀.eraseEnums es = s := by
  cases st <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem Stmt.eraseEnums_eq_switch : st.eraseEnums es = .switch e s ↔ ∃ e₀ s₀, st = .switch e₀ s₀ ∧ e₀.eraseEnums es = e ∧ s₀.eraseEnums es = s := by
  cases st <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem Stmt.eraseEnums_eq_case : st.eraseEnums es = .case lo hi s ↔ ∃ s₀, st = .case lo hi s₀ ∧ s₀.eraseEnums es = s := by
  cases st <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem Stmt.eraseEnums_eq_default : st.eraseEnums es = .default s ↔ ∃ s₀, st = .default s₀ ∧ s₀.eraseEnums es = s := by
  cases st <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem Stmt.eraseEnums_eq_label : st.eraseEnums es = .label n s ↔ ∃ s₀, st = .label n s₀ ∧ s₀.eraseEnums es = s := by
  cases st <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem Stmt.eraseEnums_eq_goto : st.eraseEnums es = .goto n ↔ st = .goto n := by
  cases st <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem Stmt.eraseEnums_eq_computedGoto : st.eraseEnums es = .computedGoto e ↔ ∃ e₀, st = .computedGoto e₀ ∧ e₀.eraseEnums es = e := by
  cases st <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem Stmt.eraseEnums_eq_break : st.eraseEnums es = .break ↔ st = .break := by
  cases st <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem Stmt.eraseEnums_eq_continue : st.eraseEnums es = .continue ↔ st = .continue := by
  cases st <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem Stmt.eraseEnums_eq_ret : st.eraseEnums es = .ret e ↔ ∃ e₀, st = .ret e₀ ∧ e₀.map (Expr.eraseEnums es) = e := by
  cases st <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem Stmt.eraseEnums_eq_null : st.eraseEnums es = .null ↔ st = .null := by
  cases st <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem Stmt.eraseEnums_eq_vlaBound : st.eraseEnums es = .vlaBound b e ↔ ∃ e₀, st = .vlaBound b e₀ ∧ e₀.eraseEnums es = e := by
  cases st <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem Stmt.eraseEnums_eq_vlaAlloc : st.eraseEnums es = .vlaAlloc x e al ↔ ∃ e₀, st = .vlaAlloc x e₀ al ∧ e₀.eraseEnums es = e := by
  cases st <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem Stmt.eraseEnums_eq_vlaFree : st.eraseEnums es = .vlaFree names ↔ st = .vlaFree names := by
  cases st <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem Stmt.eraseEnums_eq_vlaExit : st.eraseEnums es = .vlaExit names j ↔ ∃ j₀, st = .vlaExit names j₀ ∧ j₀.eraseEnums es = j := by
  cases st <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem Stmt.eraseEnums_eq_vmDecl : st.eraseEnums es = .vmDecl x ↔ st = .vmDecl x := by
  cases st <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem Stmt.eraseEnums_eq_vmStatic : st.eraseEnums es = .vmStatic x T ↔ ∃ T₀, st = .vmStatic x T₀ ∧ T₀.eraseEnums es = T := by
  cases st <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem Stmt.eraseEnums_eq_asm : st.eraseEnums es = .asm info outs ins ↔ ∃ outs₀ ins₀, st = .asm info outs₀ ins₀ ∧ outs₀.map (Expr.eraseEnums es) = outs ∧ ins₀.map (Expr.eraseEnums es) = ins := by
  cases st <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem Stmt.eraseEnums_eq_pragma : st.eraseEnums es = .pragma d ↔ st = .pragma d := by
  cases st <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem InitStep.eraseEnums_eq_store : si.eraseEnums es = .store path v ↔ ∃ v₀, si = .store path v₀ ∧ v₀.eraseEnums es = v := by
  cases si <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem InitStep.eraseEnums_eq_zero : si.eraseEnums es = .zero path ↔ si = .zero path := by
  cases si <;> simp [and_assoc, and_comm, and_left_comm]
@[simp] theorem InitStep.eraseEnums_eq_string : si.eraseEnums es = .string path units count ↔ si = .string path units count := by
  cases si <;> simp [and_assoc, and_comm, and_left_comm]
end

end

/-! ### Functions of the shape of terms -/

section
variable {es : Array EnumInfo} (P : String → Bool) (Q : String → String → Bool)

theorem namesLocalE_eraseEnums (e : Expr) : Expr.namesLocal P (e.eraseEnums es) = Expr.namesLocal P e := by
  apply Expr.rec
    (motive_1 := fun e => Expr.namesLocal P (e.eraseEnums es) = Expr.namesLocal P e)
    (motive_2 := fun n => ExprNode.namesLocal P (n.eraseEnums es) = ExprNode.namesLocal P n)
    (motive_3 := fun s => ∀ l : List InitStep, (InitStep.namesLocalL P (l.map (InitStep.eraseEnums es)) = InitStep.namesLocalL P l) → InitStep.namesLocalL P (s.eraseEnums es :: l.map (InitStep.eraseEnums es)) = InitStep.namesLocalL P (s :: l))
    (motive_4 := fun s => Stmt.namesLocal P (s.eraseEnums es) = Stmt.namesLocal P s)
    (motive_5 := fun a => Expr.namesLocalL P (a.toList.map (Expr.eraseEnums es)) = Expr.namesLocalL P a.toList)
    (motive_6 := fun a => InitStep.namesLocalL P (a.toList.map (InitStep.eraseEnums es)) = InitStep.namesLocalL P a.toList)
    (motive_7 := fun a => Stmt.namesLocalL P (a.toList.map (Stmt.eraseEnums es)) = Stmt.namesLocalL P a.toList)
    (motive_8 := fun o => Expr.namesLocalO P (o.map (Expr.eraseEnums es)) = Expr.namesLocalO P o)
    (motive_9 := fun l => Expr.namesLocalL P (l.map (Expr.eraseEnums es)) = Expr.namesLocalL P l)
    (motive_10 := fun l => InitStep.namesLocalL P (l.map (InitStep.eraseEnums es)) = InitStep.namesLocalL P l)
    (motive_11 := fun l => Stmt.namesLocalL P (l.map (Stmt.eraseEnums es)) = Stmt.namesLocalL P l)
  all_goals first
    | (intros; simp_all [Expr.namesLocal, ExprNode.namesLocal, Expr.namesLocalO, Expr.namesLocalL, InitStep.namesLocalL, Stmt.namesLocal, Stmt.namesLocalL]; done)
    | (rename_i h1 h2; intros; simp only [List.map_cons]; exact h1 _ h2 _)
    | (rename_i h1 h2; simp only [List.map_cons]; exact h1 _ h2)

theorem namesLocalS_eraseEnums (s : Stmt) : Stmt.namesLocal P (s.eraseEnums es) = Stmt.namesLocal P s := by
  apply Stmt.rec
    (motive_1 := fun e => Expr.namesLocal P (e.eraseEnums es) = Expr.namesLocal P e)
    (motive_2 := fun n => ExprNode.namesLocal P (n.eraseEnums es) = ExprNode.namesLocal P n)
    (motive_3 := fun s => ∀ l : List InitStep, (InitStep.namesLocalL P (l.map (InitStep.eraseEnums es)) = InitStep.namesLocalL P l) → InitStep.namesLocalL P (s.eraseEnums es :: l.map (InitStep.eraseEnums es)) = InitStep.namesLocalL P (s :: l))
    (motive_4 := fun s => Stmt.namesLocal P (s.eraseEnums es) = Stmt.namesLocal P s)
    (motive_5 := fun a => Expr.namesLocalL P (a.toList.map (Expr.eraseEnums es)) = Expr.namesLocalL P a.toList)
    (motive_6 := fun a => InitStep.namesLocalL P (a.toList.map (InitStep.eraseEnums es)) = InitStep.namesLocalL P a.toList)
    (motive_7 := fun a => Stmt.namesLocalL P (a.toList.map (Stmt.eraseEnums es)) = Stmt.namesLocalL P a.toList)
    (motive_8 := fun o => Expr.namesLocalO P (o.map (Expr.eraseEnums es)) = Expr.namesLocalO P o)
    (motive_9 := fun l => Expr.namesLocalL P (l.map (Expr.eraseEnums es)) = Expr.namesLocalL P l)
    (motive_10 := fun l => InitStep.namesLocalL P (l.map (InitStep.eraseEnums es)) = InitStep.namesLocalL P l)
    (motive_11 := fun l => Stmt.namesLocalL P (l.map (Stmt.eraseEnums es)) = Stmt.namesLocalL P l)
  all_goals first
    | (intros; simp_all [Expr.namesLocal, ExprNode.namesLocal, Expr.namesLocalO, Expr.namesLocalL, InitStep.namesLocalL, Stmt.namesLocal, Stmt.namesLocalL]; done)
    | (rename_i h1 h2; intros; simp only [List.map_cons]; exact h1 _ h2 _)
    | (rename_i h1 h2; simp only [List.map_cons]; exact h1 _ h2)

theorem namesLocalEs_eraseEnums (l : List Expr) : Expr.namesLocalL P (l.map (Expr.eraseEnums es)) = Expr.namesLocalL P l := by
  induction l <;> simp_all [Expr.namesLocalL, namesLocalE_eraseEnums]

theorem namesLocalSs_eraseEnums (l : List Stmt) : Stmt.namesLocalL P (l.map (Stmt.eraseEnums es)) = Stmt.namesLocalL P l := by
  induction l <;> simp_all [Stmt.namesLocalL, namesLocalS_eraseEnums]

theorem namesLocalO_eraseEnums (o : Option Expr) : Expr.namesLocalO P (o.map (Expr.eraseEnums es)) = Expr.namesLocalO P o := by
  cases o <;> simp_all [Expr.namesLocalO, namesLocalE_eraseEnums]


theorem namesGlobalE_eraseEnums (e : Expr) : Expr.namesGlobal P (e.eraseEnums es) = Expr.namesGlobal P e := by
  apply Expr.rec
    (motive_1 := fun e => Expr.namesGlobal P (e.eraseEnums es) = Expr.namesGlobal P e)
    (motive_2 := fun n => ExprNode.namesGlobal P (n.eraseEnums es) = ExprNode.namesGlobal P n)
    (motive_3 := fun s => ∀ l : List InitStep, (InitStep.namesGlobalL P (l.map (InitStep.eraseEnums es)) = InitStep.namesGlobalL P l) → InitStep.namesGlobalL P (s.eraseEnums es :: l.map (InitStep.eraseEnums es)) = InitStep.namesGlobalL P (s :: l))
    (motive_4 := fun s => Stmt.namesGlobal P (s.eraseEnums es) = Stmt.namesGlobal P s)
    (motive_5 := fun a => Expr.namesGlobalL P (a.toList.map (Expr.eraseEnums es)) = Expr.namesGlobalL P a.toList)
    (motive_6 := fun a => InitStep.namesGlobalL P (a.toList.map (InitStep.eraseEnums es)) = InitStep.namesGlobalL P a.toList)
    (motive_7 := fun a => Stmt.namesGlobalL P (a.toList.map (Stmt.eraseEnums es)) = Stmt.namesGlobalL P a.toList)
    (motive_8 := fun o => Expr.namesGlobalO P (o.map (Expr.eraseEnums es)) = Expr.namesGlobalO P o)
    (motive_9 := fun l => Expr.namesGlobalL P (l.map (Expr.eraseEnums es)) = Expr.namesGlobalL P l)
    (motive_10 := fun l => InitStep.namesGlobalL P (l.map (InitStep.eraseEnums es)) = InitStep.namesGlobalL P l)
    (motive_11 := fun l => Stmt.namesGlobalL P (l.map (Stmt.eraseEnums es)) = Stmt.namesGlobalL P l)
  all_goals first
    | (intros; simp_all [Expr.namesGlobal, ExprNode.namesGlobal, Expr.namesGlobalO, Expr.namesGlobalL, InitStep.namesGlobalL, Stmt.namesGlobal, Stmt.namesGlobalL]; done)
    | (rename_i h1 h2; intros; simp only [List.map_cons]; exact h1 _ h2 _)
    | (rename_i h1 h2; simp only [List.map_cons]; exact h1 _ h2)

theorem namesGlobalS_eraseEnums (s : Stmt) : Stmt.namesGlobal P (s.eraseEnums es) = Stmt.namesGlobal P s := by
  apply Stmt.rec
    (motive_1 := fun e => Expr.namesGlobal P (e.eraseEnums es) = Expr.namesGlobal P e)
    (motive_2 := fun n => ExprNode.namesGlobal P (n.eraseEnums es) = ExprNode.namesGlobal P n)
    (motive_3 := fun s => ∀ l : List InitStep, (InitStep.namesGlobalL P (l.map (InitStep.eraseEnums es)) = InitStep.namesGlobalL P l) → InitStep.namesGlobalL P (s.eraseEnums es :: l.map (InitStep.eraseEnums es)) = InitStep.namesGlobalL P (s :: l))
    (motive_4 := fun s => Stmt.namesGlobal P (s.eraseEnums es) = Stmt.namesGlobal P s)
    (motive_5 := fun a => Expr.namesGlobalL P (a.toList.map (Expr.eraseEnums es)) = Expr.namesGlobalL P a.toList)
    (motive_6 := fun a => InitStep.namesGlobalL P (a.toList.map (InitStep.eraseEnums es)) = InitStep.namesGlobalL P a.toList)
    (motive_7 := fun a => Stmt.namesGlobalL P (a.toList.map (Stmt.eraseEnums es)) = Stmt.namesGlobalL P a.toList)
    (motive_8 := fun o => Expr.namesGlobalO P (o.map (Expr.eraseEnums es)) = Expr.namesGlobalO P o)
    (motive_9 := fun l => Expr.namesGlobalL P (l.map (Expr.eraseEnums es)) = Expr.namesGlobalL P l)
    (motive_10 := fun l => InitStep.namesGlobalL P (l.map (InitStep.eraseEnums es)) = InitStep.namesGlobalL P l)
    (motive_11 := fun l => Stmt.namesGlobalL P (l.map (Stmt.eraseEnums es)) = Stmt.namesGlobalL P l)
  all_goals first
    | (intros; simp_all [Expr.namesGlobal, ExprNode.namesGlobal, Expr.namesGlobalO, Expr.namesGlobalL, InitStep.namesGlobalL, Stmt.namesGlobal, Stmt.namesGlobalL]; done)
    | (rename_i h1 h2; intros; simp only [List.map_cons]; exact h1 _ h2 _)
    | (rename_i h1 h2; simp only [List.map_cons]; exact h1 _ h2)

theorem namesGlobalEs_eraseEnums (l : List Expr) : Expr.namesGlobalL P (l.map (Expr.eraseEnums es)) = Expr.namesGlobalL P l := by
  induction l <;> simp_all [Expr.namesGlobalL, namesGlobalE_eraseEnums]

theorem namesGlobalSs_eraseEnums (l : List Stmt) : Stmt.namesGlobalL P (l.map (Stmt.eraseEnums es)) = Stmt.namesGlobalL P l := by
  induction l <;> simp_all [Stmt.namesGlobalL, namesGlobalS_eraseEnums]

theorem namesGlobalO_eraseEnums (o : Option Expr) : Expr.namesGlobalO P (o.map (Expr.eraseEnums es)) = Expr.namesGlobalO P o := by
  cases o <;> simp_all [Expr.namesGlobalO, namesGlobalE_eraseEnums]


theorem takesLabelE_eraseEnums (e : Expr) : Expr.takesLabel Q (e.eraseEnums es) = Expr.takesLabel Q e := by
  apply Expr.rec
    (motive_1 := fun e => Expr.takesLabel Q (e.eraseEnums es) = Expr.takesLabel Q e)
    (motive_2 := fun n => ExprNode.takesLabel Q (n.eraseEnums es) = ExprNode.takesLabel Q n)
    (motive_3 := fun s => ∀ l : List InitStep, (InitStep.takesLabelL Q (l.map (InitStep.eraseEnums es)) = InitStep.takesLabelL Q l) → InitStep.takesLabelL Q (s.eraseEnums es :: l.map (InitStep.eraseEnums es)) = InitStep.takesLabelL Q (s :: l))
    (motive_4 := fun s => Stmt.takesLabel Q (s.eraseEnums es) = Stmt.takesLabel Q s)
    (motive_5 := fun a => Expr.takesLabelL Q (a.toList.map (Expr.eraseEnums es)) = Expr.takesLabelL Q a.toList)
    (motive_6 := fun a => InitStep.takesLabelL Q (a.toList.map (InitStep.eraseEnums es)) = InitStep.takesLabelL Q a.toList)
    (motive_7 := fun a => Stmt.takesLabelL Q (a.toList.map (Stmt.eraseEnums es)) = Stmt.takesLabelL Q a.toList)
    (motive_8 := fun o => Expr.takesLabelO Q (o.map (Expr.eraseEnums es)) = Expr.takesLabelO Q o)
    (motive_9 := fun l => Expr.takesLabelL Q (l.map (Expr.eraseEnums es)) = Expr.takesLabelL Q l)
    (motive_10 := fun l => InitStep.takesLabelL Q (l.map (InitStep.eraseEnums es)) = InitStep.takesLabelL Q l)
    (motive_11 := fun l => Stmt.takesLabelL Q (l.map (Stmt.eraseEnums es)) = Stmt.takesLabelL Q l)
  all_goals first
    | (intros; simp_all [Expr.takesLabel, ExprNode.takesLabel, Expr.takesLabelO, Expr.takesLabelL, InitStep.takesLabelL, Stmt.takesLabel, Stmt.takesLabelL]; done)
    | (rename_i h1 h2; intros; simp only [List.map_cons]; exact h1 _ h2 _)
    | (rename_i h1 h2; simp only [List.map_cons]; exact h1 _ h2)

theorem takesLabelS_eraseEnums (s : Stmt) : Stmt.takesLabel Q (s.eraseEnums es) = Stmt.takesLabel Q s := by
  apply Stmt.rec
    (motive_1 := fun e => Expr.takesLabel Q (e.eraseEnums es) = Expr.takesLabel Q e)
    (motive_2 := fun n => ExprNode.takesLabel Q (n.eraseEnums es) = ExprNode.takesLabel Q n)
    (motive_3 := fun s => ∀ l : List InitStep, (InitStep.takesLabelL Q (l.map (InitStep.eraseEnums es)) = InitStep.takesLabelL Q l) → InitStep.takesLabelL Q (s.eraseEnums es :: l.map (InitStep.eraseEnums es)) = InitStep.takesLabelL Q (s :: l))
    (motive_4 := fun s => Stmt.takesLabel Q (s.eraseEnums es) = Stmt.takesLabel Q s)
    (motive_5 := fun a => Expr.takesLabelL Q (a.toList.map (Expr.eraseEnums es)) = Expr.takesLabelL Q a.toList)
    (motive_6 := fun a => InitStep.takesLabelL Q (a.toList.map (InitStep.eraseEnums es)) = InitStep.takesLabelL Q a.toList)
    (motive_7 := fun a => Stmt.takesLabelL Q (a.toList.map (Stmt.eraseEnums es)) = Stmt.takesLabelL Q a.toList)
    (motive_8 := fun o => Expr.takesLabelO Q (o.map (Expr.eraseEnums es)) = Expr.takesLabelO Q o)
    (motive_9 := fun l => Expr.takesLabelL Q (l.map (Expr.eraseEnums es)) = Expr.takesLabelL Q l)
    (motive_10 := fun l => InitStep.takesLabelL Q (l.map (InitStep.eraseEnums es)) = InitStep.takesLabelL Q l)
    (motive_11 := fun l => Stmt.takesLabelL Q (l.map (Stmt.eraseEnums es)) = Stmt.takesLabelL Q l)
  all_goals first
    | (intros; simp_all [Expr.takesLabel, ExprNode.takesLabel, Expr.takesLabelO, Expr.takesLabelL, InitStep.takesLabelL, Stmt.takesLabel, Stmt.takesLabelL]; done)
    | (rename_i h1 h2; intros; simp only [List.map_cons]; exact h1 _ h2 _)
    | (rename_i h1 h2; simp only [List.map_cons]; exact h1 _ h2)

theorem takesLabelEs_eraseEnums (l : List Expr) : Expr.takesLabelL Q (l.map (Expr.eraseEnums es)) = Expr.takesLabelL Q l := by
  induction l <;> simp_all [Expr.takesLabelL, takesLabelE_eraseEnums]

theorem takesLabelSs_eraseEnums (l : List Stmt) : Stmt.takesLabelL Q (l.map (Stmt.eraseEnums es)) = Stmt.takesLabelL Q l := by
  induction l <;> simp_all [Stmt.takesLabelL, takesLabelS_eraseEnums]

theorem takesLabelO_eraseEnums (o : Option Expr) : Expr.takesLabelO Q (o.map (Expr.eraseEnums es)) = Expr.takesLabelO Q o := by
  cases o <;> simp_all [Expr.takesLabelO, takesLabelE_eraseEnums]


theorem bindersE_eraseEnums (e : Expr) : ∀ acc : List String × List String, bindersE acc (e.eraseEnums es) = bindersE acc e := by
  apply Expr.rec
    (motive_1 := fun e => ∀ acc : List String × List String, bindersE acc (e.eraseEnums es) = bindersE acc e)
    (motive_2 := fun n => ∀ acc : List String × List String, bindersN acc (n.eraseEnums es) = bindersN acc n)
    (motive_3 := fun s => ∀ l : List InitStep, (∀ acc : List String × List String, bindersIs acc (l.map (InitStep.eraseEnums es)) = bindersIs acc l) → ∀ acc : List String × List String, bindersIs acc (s.eraseEnums es :: l.map (InitStep.eraseEnums es)) = bindersIs acc (s :: l))
    (motive_4 := fun s => ∀ acc : List String × List String, bindersS acc (s.eraseEnums es) = bindersS acc s)
    (motive_5 := fun a => ∀ acc : List String × List String, bindersEs acc (a.toList.map (Expr.eraseEnums es)) = bindersEs acc a.toList)
    (motive_6 := fun a => ∀ acc : List String × List String, bindersIs acc (a.toList.map (InitStep.eraseEnums es)) = bindersIs acc a.toList)
    (motive_7 := fun a => ∀ acc : List String × List String, bindersSs acc (a.toList.map (Stmt.eraseEnums es)) = bindersSs acc a.toList)
    (motive_8 := fun o => ∀ acc : List String × List String, bindersO acc (o.map (Expr.eraseEnums es)) = bindersO acc o)
    (motive_9 := fun l => ∀ acc : List String × List String, bindersEs acc (l.map (Expr.eraseEnums es)) = bindersEs acc l)
    (motive_10 := fun l => ∀ acc : List String × List String, bindersIs acc (l.map (InitStep.eraseEnums es)) = bindersIs acc l)
    (motive_11 := fun l => ∀ acc : List String × List String, bindersSs acc (l.map (Stmt.eraseEnums es)) = bindersSs acc l)
  all_goals first
    | (intros; simp_all [bindersE, bindersN, bindersO, bindersEs, bindersIs, bindersS, bindersSs]; done)
    | (rename_i h1 h2; intros; simp only [List.map_cons]; exact h1 _ h2 _)
    | (rename_i h1 h2; simp only [List.map_cons]; exact h1 _ h2)

theorem bindersS_eraseEnums (s : Stmt) : ∀ acc : List String × List String, bindersS acc (s.eraseEnums es) = bindersS acc s := by
  apply Stmt.rec
    (motive_1 := fun e => ∀ acc : List String × List String, bindersE acc (e.eraseEnums es) = bindersE acc e)
    (motive_2 := fun n => ∀ acc : List String × List String, bindersN acc (n.eraseEnums es) = bindersN acc n)
    (motive_3 := fun s => ∀ l : List InitStep, (∀ acc : List String × List String, bindersIs acc (l.map (InitStep.eraseEnums es)) = bindersIs acc l) → ∀ acc : List String × List String, bindersIs acc (s.eraseEnums es :: l.map (InitStep.eraseEnums es)) = bindersIs acc (s :: l))
    (motive_4 := fun s => ∀ acc : List String × List String, bindersS acc (s.eraseEnums es) = bindersS acc s)
    (motive_5 := fun a => ∀ acc : List String × List String, bindersEs acc (a.toList.map (Expr.eraseEnums es)) = bindersEs acc a.toList)
    (motive_6 := fun a => ∀ acc : List String × List String, bindersIs acc (a.toList.map (InitStep.eraseEnums es)) = bindersIs acc a.toList)
    (motive_7 := fun a => ∀ acc : List String × List String, bindersSs acc (a.toList.map (Stmt.eraseEnums es)) = bindersSs acc a.toList)
    (motive_8 := fun o => ∀ acc : List String × List String, bindersO acc (o.map (Expr.eraseEnums es)) = bindersO acc o)
    (motive_9 := fun l => ∀ acc : List String × List String, bindersEs acc (l.map (Expr.eraseEnums es)) = bindersEs acc l)
    (motive_10 := fun l => ∀ acc : List String × List String, bindersIs acc (l.map (InitStep.eraseEnums es)) = bindersIs acc l)
    (motive_11 := fun l => ∀ acc : List String × List String, bindersSs acc (l.map (Stmt.eraseEnums es)) = bindersSs acc l)
  all_goals first
    | (intros; simp_all [bindersE, bindersN, bindersO, bindersEs, bindersIs, bindersS, bindersSs]; done)
    | (rename_i h1 h2; intros; simp only [List.map_cons]; exact h1 _ h2 _)
    | (rename_i h1 h2; simp only [List.map_cons]; exact h1 _ h2)

theorem bindersEs_eraseEnums (l : List Expr) : ∀ acc : List String × List String, bindersEs acc (l.map (Expr.eraseEnums es)) = bindersEs acc l := by
  induction l <;> simp_all [bindersEs, bindersE_eraseEnums]

theorem bindersSs_eraseEnums (l : List Stmt) : ∀ acc : List String × List String, bindersSs acc (l.map (Stmt.eraseEnums es)) = bindersSs acc l := by
  induction l <;> simp_all [bindersSs, bindersS_eraseEnums]

theorem bindersO_eraseEnums (o : Option Expr) : ∀ acc : List String × List String, bindersO acc (o.map (Expr.eraseEnums es)) = bindersO acc o := by
  cases o <;> simp_all [bindersO, bindersE_eraseEnums]


theorem vmStaticsE_eraseEnums (e : Expr) : ∀ acc : List String, vmStaticsE acc (e.eraseEnums es) = vmStaticsE acc e := by
  apply Expr.rec
    (motive_1 := fun e => ∀ acc : List String, vmStaticsE acc (e.eraseEnums es) = vmStaticsE acc e)
    (motive_2 := fun n => ∀ acc : List String, vmStaticsN acc (n.eraseEnums es) = vmStaticsN acc n)
    (motive_3 := fun s => ∀ l : List InitStep, (∀ acc : List String, vmStaticsIs acc (l.map (InitStep.eraseEnums es)) = vmStaticsIs acc l) → ∀ acc : List String, vmStaticsIs acc (s.eraseEnums es :: l.map (InitStep.eraseEnums es)) = vmStaticsIs acc (s :: l))
    (motive_4 := fun s => ∀ acc : List String, vmStaticsS acc (s.eraseEnums es) = vmStaticsS acc s)
    (motive_5 := fun a => ∀ acc : List String, vmStaticsEs acc (a.toList.map (Expr.eraseEnums es)) = vmStaticsEs acc a.toList)
    (motive_6 := fun a => ∀ acc : List String, vmStaticsIs acc (a.toList.map (InitStep.eraseEnums es)) = vmStaticsIs acc a.toList)
    (motive_7 := fun a => ∀ acc : List String, vmStaticsSs acc (a.toList.map (Stmt.eraseEnums es)) = vmStaticsSs acc a.toList)
    (motive_8 := fun o => ∀ acc : List String, vmStaticsO acc (o.map (Expr.eraseEnums es)) = vmStaticsO acc o)
    (motive_9 := fun l => ∀ acc : List String, vmStaticsEs acc (l.map (Expr.eraseEnums es)) = vmStaticsEs acc l)
    (motive_10 := fun l => ∀ acc : List String, vmStaticsIs acc (l.map (InitStep.eraseEnums es)) = vmStaticsIs acc l)
    (motive_11 := fun l => ∀ acc : List String, vmStaticsSs acc (l.map (Stmt.eraseEnums es)) = vmStaticsSs acc l)
  all_goals first
    | (intros; simp_all [vmStaticsE, vmStaticsN, vmStaticsO, vmStaticsEs, vmStaticsIs, vmStaticsS, vmStaticsSs]; done)
    | (rename_i h1 h2; intros; simp only [List.map_cons]; exact h1 _ h2 _)
    | (rename_i h1 h2; simp only [List.map_cons]; exact h1 _ h2)

theorem vmStaticsS_eraseEnums (s : Stmt) : ∀ acc : List String, vmStaticsS acc (s.eraseEnums es) = vmStaticsS acc s := by
  apply Stmt.rec
    (motive_1 := fun e => ∀ acc : List String, vmStaticsE acc (e.eraseEnums es) = vmStaticsE acc e)
    (motive_2 := fun n => ∀ acc : List String, vmStaticsN acc (n.eraseEnums es) = vmStaticsN acc n)
    (motive_3 := fun s => ∀ l : List InitStep, (∀ acc : List String, vmStaticsIs acc (l.map (InitStep.eraseEnums es)) = vmStaticsIs acc l) → ∀ acc : List String, vmStaticsIs acc (s.eraseEnums es :: l.map (InitStep.eraseEnums es)) = vmStaticsIs acc (s :: l))
    (motive_4 := fun s => ∀ acc : List String, vmStaticsS acc (s.eraseEnums es) = vmStaticsS acc s)
    (motive_5 := fun a => ∀ acc : List String, vmStaticsEs acc (a.toList.map (Expr.eraseEnums es)) = vmStaticsEs acc a.toList)
    (motive_6 := fun a => ∀ acc : List String, vmStaticsIs acc (a.toList.map (InitStep.eraseEnums es)) = vmStaticsIs acc a.toList)
    (motive_7 := fun a => ∀ acc : List String, vmStaticsSs acc (a.toList.map (Stmt.eraseEnums es)) = vmStaticsSs acc a.toList)
    (motive_8 := fun o => ∀ acc : List String, vmStaticsO acc (o.map (Expr.eraseEnums es)) = vmStaticsO acc o)
    (motive_9 := fun l => ∀ acc : List String, vmStaticsEs acc (l.map (Expr.eraseEnums es)) = vmStaticsEs acc l)
    (motive_10 := fun l => ∀ acc : List String, vmStaticsIs acc (l.map (InitStep.eraseEnums es)) = vmStaticsIs acc l)
    (motive_11 := fun l => ∀ acc : List String, vmStaticsSs acc (l.map (Stmt.eraseEnums es)) = vmStaticsSs acc l)
  all_goals first
    | (intros; simp_all [vmStaticsE, vmStaticsN, vmStaticsO, vmStaticsEs, vmStaticsIs, vmStaticsS, vmStaticsSs]; done)
    | (rename_i h1 h2; intros; simp only [List.map_cons]; exact h1 _ h2 _)
    | (rename_i h1 h2; simp only [List.map_cons]; exact h1 _ h2)

theorem vmStaticsEs_eraseEnums (l : List Expr) : ∀ acc : List String, vmStaticsEs acc (l.map (Expr.eraseEnums es)) = vmStaticsEs acc l := by
  induction l <;> simp_all [vmStaticsEs, vmStaticsE_eraseEnums]

theorem vmStaticsSs_eraseEnums (l : List Stmt) : ∀ acc : List String, vmStaticsSs acc (l.map (Stmt.eraseEnums es)) = vmStaticsSs acc l := by
  induction l <;> simp_all [vmStaticsSs, vmStaticsS_eraseEnums]

theorem vmStaticsO_eraseEnums (o : Option Expr) : ∀ acc : List String, vmStaticsO acc (o.map (Expr.eraseEnums es)) = vmStaticsO acc o := by
  cases o <;> simp_all [vmStaticsO, vmStaticsE_eraseEnums]


theorem entryInfoE_eraseEnums (e : Expr) : ∀ acc : List String × List String, entryInfoE acc (e.eraseEnums es) = entryInfoE acc e := by
  apply Expr.rec
    (motive_1 := fun e => ∀ acc : List String × List String, entryInfoE acc (e.eraseEnums es) = entryInfoE acc e)
    (motive_2 := fun n => ∀ acc : List String × List String, entryInfoN acc (n.eraseEnums es) = entryInfoN acc n)
    (motive_3 := fun s => ∀ l : List InitStep, (∀ acc : List String × List String, entryInfoIs acc (l.map (InitStep.eraseEnums es)) = entryInfoIs acc l) → ∀ acc : List String × List String, entryInfoIs acc (s.eraseEnums es :: l.map (InitStep.eraseEnums es)) = entryInfoIs acc (s :: l))
    (motive_4 := fun s => ∀ acc : List String × List String, entryInfoS acc (s.eraseEnums es) = entryInfoS acc s)
    (motive_5 := fun a => ∀ acc : List String × List String, entryInfoEs acc (a.toList.map (Expr.eraseEnums es)) = entryInfoEs acc a.toList)
    (motive_6 := fun a => ∀ acc : List String × List String, entryInfoIs acc (a.toList.map (InitStep.eraseEnums es)) = entryInfoIs acc a.toList)
    (motive_7 := fun a => ∀ acc : List String × List String, entryInfoSs acc (a.toList.map (Stmt.eraseEnums es)) = entryInfoSs acc a.toList)
    (motive_8 := fun o => ∀ acc : List String × List String, entryInfoO acc (o.map (Expr.eraseEnums es)) = entryInfoO acc o)
    (motive_9 := fun l => ∀ acc : List String × List String, entryInfoEs acc (l.map (Expr.eraseEnums es)) = entryInfoEs acc l)
    (motive_10 := fun l => ∀ acc : List String × List String, entryInfoIs acc (l.map (InitStep.eraseEnums es)) = entryInfoIs acc l)
    (motive_11 := fun l => ∀ acc : List String × List String, entryInfoSs acc (l.map (Stmt.eraseEnums es)) = entryInfoSs acc l)
  all_goals first
    | (intros; simp_all [entryInfoE, entryInfoN, entryInfoO, entryInfoEs, entryInfoIs, entryInfoS, entryInfoSs]; done)
    | (rename_i h1 h2; intros; simp only [List.map_cons]; exact h1 _ h2 _)
    | (rename_i h1 h2; simp only [List.map_cons]; exact h1 _ h2)

theorem entryInfoS_eraseEnums (s : Stmt) : ∀ acc : List String × List String, entryInfoS acc (s.eraseEnums es) = entryInfoS acc s := by
  apply Stmt.rec
    (motive_1 := fun e => ∀ acc : List String × List String, entryInfoE acc (e.eraseEnums es) = entryInfoE acc e)
    (motive_2 := fun n => ∀ acc : List String × List String, entryInfoN acc (n.eraseEnums es) = entryInfoN acc n)
    (motive_3 := fun s => ∀ l : List InitStep, (∀ acc : List String × List String, entryInfoIs acc (l.map (InitStep.eraseEnums es)) = entryInfoIs acc l) → ∀ acc : List String × List String, entryInfoIs acc (s.eraseEnums es :: l.map (InitStep.eraseEnums es)) = entryInfoIs acc (s :: l))
    (motive_4 := fun s => ∀ acc : List String × List String, entryInfoS acc (s.eraseEnums es) = entryInfoS acc s)
    (motive_5 := fun a => ∀ acc : List String × List String, entryInfoEs acc (a.toList.map (Expr.eraseEnums es)) = entryInfoEs acc a.toList)
    (motive_6 := fun a => ∀ acc : List String × List String, entryInfoIs acc (a.toList.map (InitStep.eraseEnums es)) = entryInfoIs acc a.toList)
    (motive_7 := fun a => ∀ acc : List String × List String, entryInfoSs acc (a.toList.map (Stmt.eraseEnums es)) = entryInfoSs acc a.toList)
    (motive_8 := fun o => ∀ acc : List String × List String, entryInfoO acc (o.map (Expr.eraseEnums es)) = entryInfoO acc o)
    (motive_9 := fun l => ∀ acc : List String × List String, entryInfoEs acc (l.map (Expr.eraseEnums es)) = entryInfoEs acc l)
    (motive_10 := fun l => ∀ acc : List String × List String, entryInfoIs acc (l.map (InitStep.eraseEnums es)) = entryInfoIs acc l)
    (motive_11 := fun l => ∀ acc : List String × List String, entryInfoSs acc (l.map (Stmt.eraseEnums es)) = entryInfoSs acc l)
  all_goals first
    | (intros; simp_all [entryInfoE, entryInfoN, entryInfoO, entryInfoEs, entryInfoIs, entryInfoS, entryInfoSs]; done)
    | (rename_i h1 h2; intros; simp only [List.map_cons]; exact h1 _ h2 _)
    | (rename_i h1 h2; simp only [List.map_cons]; exact h1 _ h2)

theorem entryInfoEs_eraseEnums (l : List Expr) : ∀ acc : List String × List String, entryInfoEs acc (l.map (Expr.eraseEnums es)) = entryInfoEs acc l := by
  induction l <;> simp_all [entryInfoEs, entryInfoE_eraseEnums]

theorem entryInfoSs_eraseEnums (l : List Stmt) : ∀ acc : List String × List String, entryInfoSs acc (l.map (Stmt.eraseEnums es)) = entryInfoSs acc l := by
  induction l <;> simp_all [entryInfoSs, entryInfoS_eraseEnums]

theorem entryInfoO_eraseEnums (o : Option Expr) : ∀ acc : List String × List String, entryInfoO acc (o.map (Expr.eraseEnums es)) = entryInfoO acc o := by
  cases o <;> simp_all [entryInfoO, entryInfoE_eraseEnums]


end

section
variable {es : Array EnumInfo}

theorem isForWithInit_eraseEnums (s : Stmt) : isForWithInit (s.eraseEnums es) = isForWithInit s := by
  cases s <;> simp [isForWithInit]
theorem forDeclStmtOK_eraseEnums (objs : List String) (s : Stmt) :
    forDeclStmtOK objs (s.eraseEnums es) = forDeclStmtOK objs s := by
  cases s <;> simp [forDeclStmtOK]
theorem forDeclObjectOK_eraseEnums (locals : List String) (pre : List Stmt) :
    forDeclObjectOK locals (pre.map (Stmt.eraseEnums es)) = forDeclObjectOK locals pre := by
  funext x; simp only [forDeclObjectOK, List.any_map]
  congr 2; funext s; cases s <;> rfl
theorem forClauseOK_eraseEnums (locals : List String) (pre : List Stmt) (i : ForInit) :
    forClauseOK locals (pre.map (Stmt.eraseEnums es)) i = forClauseOK locals pre i := by
  cases i with
  | none => rfl
  | expr => rcases pre with _ | ⟨s, _ | _⟩ <;> (try cases s) <;> simp [forClauseOK]
  | decl objs =>
    simp only [forClauseOK, forDeclObjectOK_eraseEnums, List.all_map, Function.comp_def, forDeclStmtOK_eraseEnums]
theorem forClausePlaced_eraseEnums (locals : List String) (body : List Stmt) :
    forClausePlaced locals (body.map (Stmt.eraseEnums es)) = forClausePlaced locals body := by
  unfold forClausePlaced
  simp only
  repeat' split
  all_goals simp_all [List.getLast?_map, List.any_map, Function.comp_def, isForWithInit_eraseEnums,
    -List.map_dropLast, ← List.map_dropLast, forClauseOK_eraseEnums, and_assoc, Option.map_eq_some_iff]
  all_goals grind

theorem bufferForms_all :
    (∀ e : Expr, bufferFormsE (e.eraseEnums es) = bufferFormsE e) ∧
    (∀ n : ExprNode, bufferFormsN (n.eraseEnums es) = bufferFormsN n) ∧
    (∀ o : Option Expr, bufferFormsO (o.map (Expr.eraseEnums es)) = bufferFormsO o) ∧
    (∀ l : List Stmt, bufferFormsSs (l.map (Stmt.eraseEnums es)) = bufferFormsSs l) ∧
    (∀ s : Stmt, bufferFormsS (s.eraseEnums es) = bufferFormsS s) ∧
    (∀ l : List Expr, bufferFormsEs (l.map (Expr.eraseEnums es)) = bufferFormsEs l) ∧
    (∀ l : List InitStep, bufferFormsIs (l.map (InitStep.eraseEnums es)) = bufferFormsIs l) := by
  apply bufferFormsE.mutual_induct
  all_goals intros
  all_goals try (simp_all [bufferFormsE, bufferFormsN, bufferFormsO, bufferFormsEs, bufferFormsIs, bufferFormsS, bufferFormsSs]; done)
  · rename_i T _ _ _ _
    rcases T with ⟨ty, q, w⟩
    cases ty
    all_goals simp_all [bufferFormsE, QualType.ty]
  · rename_i h1 h2 h3 ih
    rw [Expr.eraseEnums_mk, bufferFormsE.eq_4 _ _ _ _ h1 h2 h3, bufferFormsE.eq_4, ih]
    all_goals intros; rename_i h; simp at h; grind

theorem forInits_all : (∀ e : Expr, forInitsE (e.eraseEnums es) = forInitsE e) ∧
    (∀ s : Stmt, forInitsS (s.eraseEnums es) = forInitsS s ∧ ∀ l : List Stmt,
        forInitsBody (l.map (Stmt.eraseEnums es)) = forInitsBody l →
        forInitsBody (s.eraseEnums es :: l.map (Stmt.eraseEnums es)) = forInitsBody (s :: l)) := by
  refine ⟨fun e => ?_, fun s => ?_⟩
  · apply Expr.rec (motive_1 := fun e => forInitsE (e.eraseEnums es) = forInitsE e)
      (motive_2 := fun n => forInitsN (n.eraseEnums es) = forInitsN n)
      (motive_3 := fun s => ∀ l : List InitStep, forInitsIs (l.map (InitStep.eraseEnums es)) = forInitsIs l →
        forInitsIs (s.eraseEnums es :: l.map (InitStep.eraseEnums es)) = forInitsIs (s :: l))
      (motive_4 := fun s => forInitsS (s.eraseEnums es) = forInitsS s ∧ ∀ l : List Stmt,
        forInitsBody (l.map (Stmt.eraseEnums es)) = forInitsBody l →
        forInitsBody (s.eraseEnums es :: l.map (Stmt.eraseEnums es)) = forInitsBody (s :: l))
      (motive_5 := fun a => forInitsEs (a.toList.map (Expr.eraseEnums es)) = forInitsEs a.toList)
      (motive_6 := fun a => forInitsIs (a.toList.map (InitStep.eraseEnums es)) = forInitsIs a.toList)
      (motive_7 := fun a => forInitsSs (a.toList.map (Stmt.eraseEnums es)) = forInitsSs a.toList ∧
        forInitsBody (a.toList.map (Stmt.eraseEnums es)) = forInitsBody a.toList)
      (motive_8 := fun o => forInitsO (o.map (Expr.eraseEnums es)) = forInitsO o)
      (motive_9 := fun l => forInitsEs (l.map (Expr.eraseEnums es)) = forInitsEs l)
      (motive_10 := fun l => forInitsIs (l.map (InitStep.eraseEnums es)) = forInitsIs l)
      (motive_11 := fun l => forInitsSs (l.map (Stmt.eraseEnums es)) = forInitsSs l ∧
        forInitsBody (l.map (Stmt.eraseEnums es)) = forInitsBody l)
    all_goals first
      | (intros; simp_all [forInitsE, forInitsN, forInitsO, forInitsEs, forInitsIs, forInitsS, forInitsSs,
          forInitsBody, forClausePlaced_eraseEnums]; done)
      | (rename_i h1 h2; simp only [List.map_cons]; exact h1 _ h2)
      | (rename_i h1 h2; simp only [List.map_cons]; exact ⟨by simp_all [forInitsSs], h1.2 _ h2.2⟩)
  · apply Stmt.rec (motive_1 := fun e => forInitsE (e.eraseEnums es) = forInitsE e)
      (motive_2 := fun n => forInitsN (n.eraseEnums es) = forInitsN n)
      (motive_3 := fun s => ∀ l : List InitStep, forInitsIs (l.map (InitStep.eraseEnums es)) = forInitsIs l →
        forInitsIs (s.eraseEnums es :: l.map (InitStep.eraseEnums es)) = forInitsIs (s :: l))
      (motive_4 := fun s => forInitsS (s.eraseEnums es) = forInitsS s ∧ ∀ l : List Stmt,
        forInitsBody (l.map (Stmt.eraseEnums es)) = forInitsBody l →
        forInitsBody (s.eraseEnums es :: l.map (Stmt.eraseEnums es)) = forInitsBody (s :: l))
      (motive_5 := fun a => forInitsEs (a.toList.map (Expr.eraseEnums es)) = forInitsEs a.toList)
      (motive_6 := fun a => forInitsIs (a.toList.map (InitStep.eraseEnums es)) = forInitsIs a.toList)
      (motive_7 := fun a => forInitsSs (a.toList.map (Stmt.eraseEnums es)) = forInitsSs a.toList ∧
        forInitsBody (a.toList.map (Stmt.eraseEnums es)) = forInitsBody a.toList)
      (motive_8 := fun o => forInitsO (o.map (Expr.eraseEnums es)) = forInitsO o)
      (motive_9 := fun l => forInitsEs (l.map (Expr.eraseEnums es)) = forInitsEs l)
      (motive_10 := fun l => forInitsIs (l.map (InitStep.eraseEnums es)) = forInitsIs l)
      (motive_11 := fun l => forInitsSs (l.map (Stmt.eraseEnums es)) = forInitsSs l ∧
        forInitsBody (l.map (Stmt.eraseEnums es)) = forInitsBody l)
    all_goals first
      | (intros; simp_all [forInitsE, forInitsN, forInitsO, forInitsEs, forInitsIs, forInitsS, forInitsSs,
          forInitsBody, forClausePlaced_eraseEnums]; done)
      | (rename_i h1 h2; simp only [List.map_cons]; exact h1 _ h2)
      | (rename_i h1 h2; simp only [List.map_cons]; exact ⟨by simp_all [forInitsSs], h1.2 _ h2.2⟩)

@[simp] theorem Live.after_eraseEnums (live : Live) (s : Stmt) : live.after (s.eraseEnums es) = live.after s := by
  cases s <;> rfl

theorem isTransparentArg_eraseEnums (e : Expr) : (e.eraseEnums es).isTransparentArg = e.isTransparentArg := by
  rcases e with ⟨n, T, c, l⟩; cases n <;> (try cases ‹ConvKind›) <;> simp [Expr.isTransparentArg]
theorem argOperand_eraseEnums (e : Expr) : (e.eraseEnums es).argOperand = e.argOperand.eraseEnums es := by
  rcases e with ⟨n, T, c, l⟩; cases n <;> (try cases ‹ConvKind›) <;> simp [Expr.argOperand]
theorem isVaArgPack_eraseEnums (e : Expr) : (e.eraseEnums es).isVaArgPack = e.isVaArgPack := by
  rcases e with ⟨n, T, c, l⟩; cases n <;> (try cases ‹Builtin›) <;> simp [Expr.isVaArgPack]
theorem isBitFieldB_eraseEnums (e : Expr) : (e.eraseEnums es).isBitFieldB = e.isBitFieldB := by
  rcases e with ⟨n, T, c, l⟩; cases n <;> simp [Expr.isBitFieldB]
theorem isIntConstB_eraseEnums (e : Expr) : (e.eraseEnums es).isIntConstB = e.isIntConstB := by
  rcases e with ⟨n, T, c, l⟩; cases n <;> simp [Expr.isIntConstB]
theorem isJump_eraseEnums (s : Stmt) : (s.eraseEnums es).isJump = s.isJump := by
  cases s <;> rfl

theorem labelsAcc_eraseEnums (s : Stmt) : ∀ live acc, labelsAcc live acc (s.eraseEnums es) = labelsAcc live acc s := by
  apply Stmt.rec (motive_1 := fun _ => True) (motive_2 := fun _ => True) (motive_3 := fun _ => True)
    (motive_4 := fun s => ∀ live acc, labelsAcc live acc (s.eraseEnums es) = labelsAcc live acc s)
    (motive_5 := fun _ => True) (motive_6 := fun _ => True)
    (motive_7 := fun a => ∀ live acc, labelsList live acc (a.toList.map (Stmt.eraseEnums es)) = labelsList live acc a.toList)
    (motive_8 := fun _ => True) (motive_9 := fun _ => True) (motive_10 := fun _ => True)
    (motive_11 := fun l => ∀ live acc, labelsList live acc (l.map (Stmt.eraseEnums es)) = labelsList live acc l)
  all_goals intros; simp_all [labelsAcc, labelsList]

theorem labelsList_eraseEnums (l : List Stmt) :
    ∀ live acc, labelsList live acc (l.map (Stmt.eraseEnums es)) = labelsList live acc l := by
  induction l <;> simp_all [labelsList, labelsAcc_eraseEnums]

theorem labelsOf_eraseEnums (live : Live) (l : List Stmt) :
    labelsOf live (l.map (Stmt.eraseEnums es)) = labelsOf live l := labelsList_eraseEnums l live []

theorem casesAcc_eraseEnums (s : Stmt) : ∀ live acc, casesAcc live acc (s.eraseEnums es) = casesAcc live acc s := by
  apply Stmt.rec (motive_1 := fun _ => True) (motive_2 := fun _ => True) (motive_3 := fun _ => True)
    (motive_4 := fun s => ∀ live acc, casesAcc live acc (s.eraseEnums es) = casesAcc live acc s)
    (motive_5 := fun _ => True) (motive_6 := fun _ => True)
    (motive_7 := fun a => ∀ live acc, casesList live acc (a.toList.map (Stmt.eraseEnums es)) = casesList live acc a.toList)
    (motive_8 := fun _ => True) (motive_9 := fun _ => True) (motive_10 := fun _ => True)
    (motive_11 := fun l => ∀ live acc, casesList live acc (l.map (Stmt.eraseEnums es)) = casesList live acc l)
  all_goals intros; simp_all [casesAcc, casesList]

theorem plainAddress_eraseEnums (e : Expr) : (e.eraseEnums es).plainAddress = e.plainAddress := by
  apply Expr.rec (motive_1 := fun e => (e.eraseEnums es).plainAddress = e.plainAddress)
    (motive_2 := fun n => ∀ T c l, ((Expr.mk n T c l).eraseEnums es).plainAddress = (Expr.mk n T c l).plainAddress)
    (motive_3 := fun _ => True) (motive_4 := fun _ => True)
    (motive_5 := fun _ => True) (motive_6 := fun _ => True) (motive_7 := fun _ => True)
    (motive_8 := fun _ => True) (motive_9 := fun _ => True) (motive_10 := fun _ => True) (motive_11 := fun _ => True)
  all_goals intros
  all_goals simp_all [Expr.plainAddress]


theorem effectFree_eraseEnums (e : Expr) : (e.eraseEnums es).effectFree = e.effectFree := by
  apply Expr.rec (motive_1 := fun e => (e.eraseEnums es).effectFree = e.effectFree)
    (motive_2 := fun n => ∀ T c l, ((Expr.mk n T c l).eraseEnums es).effectFree = (Expr.mk n T c l).effectFree)
    (motive_3 := fun _ => True) (motive_4 := fun _ => True)
    (motive_5 := fun a => ∀ x ∈ a.toList, (x.eraseEnums es).effectFree = x.effectFree)
    (motive_6 := fun _ => True) (motive_7 := fun _ => True)
    (motive_8 := fun _ => True)
    (motive_9 := fun l => ∀ x ∈ l, (x.eraseEnums es).effectFree = x.effectFree)
    (motive_10 := fun _ => True) (motive_11 := fun _ => True)
  case builtin =>
    intro b args name fe ih T c l
    simp only [Expr.eraseEnums_mk, ExprNode.eraseEnums_builtin]
    rw [Expr.effectFree.eq_def, Expr.effectFree.eq_def (Expr.mk _ T c l)]
    cases b <;> simp only [Expr.mk_node, Expr.mk_ty, QualType.eraseEnums_quals, Array.all_attach_val]
    all_goals rw [Array.all_map_congr _ _ _ _ (fun x hx => ih x (Array.mem_toList_iff.2 hx))]
  all_goals intros
  all_goals first
    | (simp_all; done)
    | (simp only [Expr.eraseEnums_mk]; rw [Expr.effectFree.eq_def, Expr.effectFree.eq_def (Expr.mk _ _ _ _)]; simp_all)
    | (rename_i hm; rcases List.mem_cons.1 hm with rfl | hm <;> simp_all)

theorem entryStmtAvail_eraseEnums (params declared : List String) (s : Stmt) :
    entryStmtAvail params declared (s.eraseEnums es) = entryStmtAvail params declared s := by
  cases s
  case expr e =>
    rcases e with ⟨n, T, c, l⟩
    cases n
    all_goals try rfl
    case conv k x fc fe _ => cases k <;> rfl
    rename_i a b
    rcases a with ⟨na, Ta, ca, la⟩
    cases na <;> try rfl
    rename_i v; cases v <;> try rfl
    rcases b with ⟨nb, Tb, cb, lb⟩
    cases nb <;> try rfl
    rename_i k y fc fe _
    rcases y with ⟨ny, Ty, cy, ly⟩
    cases ny <;> try rfl
    rename_i k2 z fc2 fe2 _
    cases k2 <;> try rfl
    rcases z with ⟨nz, Tz, cz, lz⟩
    cases nz <;> try rfl
    rename_i v; cases v <;> rfl
  case init n steps => rcases steps with ⟨_ | _⟩ <;> simp [entryStmtAvail]
  all_goals simp [entryStmtAvail]

theorem passedArgs_eraseEnums (args : Array Expr) :
    Expr.passedArgs (args.map (Expr.eraseEnums es)) = (Expr.passedArgs args).map (Expr.eraseEnums es) := by
  simp only [Expr.passedArgs, Array.back?_map, Option.map_map, Function.comp_def, isVaArgPack_eraseEnums]
  split <;> simp [Array.map_pop]

theorem subscriptOperandB_eraseEnums (x : Expr) : subscriptOperandB (x.eraseEnums es) = subscriptOperandB x := by
  unfold subscriptOperandB
  congr 1
  · rcases x with ⟨n, T, c, l⟩; cases n <;> (try cases ‹Bool›) <;> rfl
  · congr 1
    rcases x with ⟨n, ⟨ty, q, w⟩, c, l⟩
    cases ty <;> try rfl
    · rename_i id
      rcases CType.eraseEnums_enum_cases (es := es) id with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> simp [h]
    · rename_i pq
      rcases pq with ⟨t2, q2, w2⟩
      cases t2 <;> try rfl
      rename_i id
      rcases CType.eraseEnums_enum_cases (es := es) id with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> simp [h]

theorem isRealToComplexUsual_eraseEnums (x : Expr) :
    isRealToComplexUsual (x.eraseEnums es) = isRealToComplexUsual x := by
  rcases x with ⟨n, T, c, l⟩
  cases n <;> try rfl
  rename_i k y fc fe _
  cases k <;> try rfl
  simp [isRealToComplexUsual, isComplexTy_eraseEnums]

theorem directCallee?_eraseEnums (fn : Expr) : (fn.eraseEnums es).directCallee? = fn.directCallee? := by
  rcases fn with ⟨n, T, c, l⟩
  cases n <;> try rfl
  case conv k h fc fe _ =>
  cases k <;> try rfl
  case functionDecay =>
    rcases h with ⟨nh, Th, ch, lh⟩
    cases nh <;> rfl
  case pointerToPointer =>
    rcases h with ⟨nh, Th, ch, lh⟩
    cases nh <;> try rfl
    rename_i k2 g fc2 fe2 _
    cases k2 <;> try rfl
    rcases g with ⟨ng, ⟨tyg, qg, wg⟩, cg, lg⟩
    cases tyg <;> try rfl
    · rename_i id
      rcases CType.eraseEnums_enum_cases (es := es) id with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;>
        simp [Expr.directCallee?, h]
    · rename_i f
      rcases f with ⟨r, ps, v, pr⟩
      cases pr
      · cases ng <;> rfl
      · rfl

theorem entryDeclared_eraseEnums (s : Stmt) : entryDeclared (s.eraseEnums es) = entryDeclared s := by
  cases s <;> try rfl
  rename_i n steps
  rcases steps with ⟨_ | _⟩ <;> rfl

theorem isBlockStmt_eraseEnums (s : Stmt) : isBlockStmt (s.eraseEnums es) = isBlockStmt s := by
  cases s <;> rfl

theorem entryBounds_eraseEnums (params : List String) (l : List Stmt) :
    ∀ avail declared sets, entryBounds params avail declared sets (l.map (Stmt.eraseEnums es)) =
      entryBounds params avail declared sets l := by
  induction l with
  | nil => intros; rfl
  | cons s l ih =>
    intro avail declared sets
    simp only [List.map_cons, entryBounds, entryStmtAvail_eraseEnums, entryInfoS_eraseEnums,
      bindersS_eraseEnums, entryDeclared_eraseEnums, ih]

theorem bodyEntryBounds_eraseEnums (params : List String) (s : Stmt) :
    bodyEntryBounds params (s.eraseEnums es) = bodyEntryBounds params s := by
  cases s <;> try rfl
  rename_i ls body
  simp [bodyEntryBounds, entryBounds_eraseEnums]

end

end LeanCFrontend.Check
