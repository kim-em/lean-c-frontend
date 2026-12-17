/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.TypedSource.Basic

/-!
# Queries and traversals of the typed source tree

As those of the AST (`Ast.Expr.namesLocal`, `Ast.foldE`), for the typed
source tree, which typing runs on what it has built. They look through
`paren` nodes (`Expr.node`).
-/

namespace LeanCFrontend.TypedSource

open LeanCFrontend.Ast (VarRef)

mutual
/-- Whether an expression names a local `n` with `P n` anywhere in it
(statement expressions and compound literals included). -/
def Expr.namesLocal (P : String → Bool) : Expr → Bool
  | .mk n _ _ _ _ => ExprNode.namesLocal P n
def ExprNode.namesLocal (P : String → Bool) : ExprNode → Bool
  | .paren e | .sizeofExpr _ e => Expr.namesLocal P e
  | .var (.local n) => P n
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. => false
  | .vlaSizeof _ e | .conv _ e _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e | .atomicLoad e _ _ =>
    Expr.namesLocal P e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _
  | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _ =>
    Expr.namesLocal P a || Expr.namesLocal P b
  | .cond a b c | .atomicCompareExchange a b c _ _ _ _ _ | .vmPtrAdd a b c _ | .vmPtrDiff a b c =>
    Expr.namesLocal P a || Expr.namesLocal P b || Expr.namesLocal P c
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
    Expr.namesLocal P a || Expr.namesLocal P b
  | .vmPtrCompoundAssign a b c _ =>
    Expr.namesLocal P a || Expr.namesLocal P b || Expr.namesLocal P c
  | .atomicFence _ | .atomicSignalFence _ => false
  | .call f ⟨args⟩ _ => Expr.namesLocal P f || Expr.namesLocalL P args
  | .builtin _ ⟨args⟩ _ _ => Expr.namesLocalL P args
  | .compoundLit _ ⟨steps⟩ => InitStep.namesLocalL P steps
  | .stmtExpr _ ⟨body⟩ v => Stmt.namesLocalL P body || Expr.namesLocalO P v
def Expr.namesLocalO (P : String → Bool) : Option Expr → Bool
  | none => false
  | some e => Expr.namesLocal P e
def Expr.namesLocalL (P : String → Bool) : List Expr → Bool
  | [] => false
  | e :: es => Expr.namesLocal P e || Expr.namesLocalL P es
def InitStep.namesLocalL (P : String → Bool) : List InitStep → Bool
  | [] => false
  | .store _ v :: ss => Expr.namesLocal P v || InitStep.namesLocalL P ss
  | _ :: ss => InitStep.namesLocalL P ss
def Stmt.namesLocal (P : String → Bool) : Stmt → Bool
  | .expr e => Expr.namesLocal P e
  | .init _ ⟨steps⟩ => InitStep.namesLocalL P steps
  | .block _ ⟨body⟩ => Stmt.namesLocalL P body
  | .ite c a b => Expr.namesLocal P c || Stmt.namesLocal P a || Stmt.namesLocal P b
  | .while c s | .switch c s => Expr.namesLocal P c || Stmt.namesLocal P s
  | .doWhile s c => Stmt.namesLocal P s || Expr.namesLocal P c
  | .for c st s _ => Expr.namesLocalO P c || Expr.namesLocalO P st || Stmt.namesLocal P s
  | .case _ _ s | .default s | .label _ s => Stmt.namesLocal P s
  | .ret e => Expr.namesLocalO P e
  | .goto _ | .break | .continue | .null | .vlaFree _ | .vmDecl _ | .vmStatic .. | .pragma _ => false
  | .vlaBound _ e | .vlaAlloc _ e _ => Expr.namesLocal P e
  | .vlaExit _ j => Stmt.namesLocal P j
  | .asm _ ⟨outs⟩ ⟨ins⟩ => Expr.namesLocalL P outs || Expr.namesLocalL P ins
def Stmt.namesLocalL (P : String → Bool) : List Stmt → Bool
  | [] => false
  | s :: ss => Stmt.namesLocal P s || Stmt.namesLocalL P ss
end

mutual
/-- Whether an expression names an object or function of static storage
(`var (global n)`) with `P n` anywhere in it (statement expressions and
compound literals included). -/
def Expr.namesGlobal (P : String → Bool) : Expr → Bool
  | .mk n _ _ _ _ => ExprNode.namesGlobal P n
def ExprNode.namesGlobal (P : String → Bool) : ExprNode → Bool
  | .paren e | .sizeofExpr _ e => Expr.namesGlobal P e
  | .var (.global n _) => P n
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. => false
  | .vlaSizeof _ e | .conv _ e _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e | .atomicLoad e _ _ =>
    Expr.namesGlobal P e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _
  | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _ =>
    Expr.namesGlobal P a || Expr.namesGlobal P b
  | .cond a b c | .atomicCompareExchange a b c _ _ _ _ _ | .vmPtrAdd a b c _ | .vmPtrDiff a b c =>
    Expr.namesGlobal P a || Expr.namesGlobal P b || Expr.namesGlobal P c
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
    Expr.namesGlobal P a || Expr.namesGlobal P b
  | .vmPtrCompoundAssign a b c _ =>
    Expr.namesGlobal P a || Expr.namesGlobal P b || Expr.namesGlobal P c
  | .atomicFence _ | .atomicSignalFence _ => false
  | .call f ⟨args⟩ _ => Expr.namesGlobal P f || Expr.namesGlobalL P args
  | .builtin _ ⟨args⟩ _ _ => Expr.namesGlobalL P args
  | .compoundLit _ ⟨steps⟩ => InitStep.namesGlobalL P steps
  | .stmtExpr _ ⟨body⟩ v => Stmt.namesGlobalL P body || Expr.namesGlobalO P v
def Expr.namesGlobalO (P : String → Bool) : Option Expr → Bool
  | none => false
  | some e => Expr.namesGlobal P e
def Expr.namesGlobalL (P : String → Bool) : List Expr → Bool
  | [] => false
  | e :: es => Expr.namesGlobal P e || Expr.namesGlobalL P es
def InitStep.namesGlobalL (P : String → Bool) : List InitStep → Bool
  | [] => false
  | .store _ v :: ss => Expr.namesGlobal P v || InitStep.namesGlobalL P ss
  | _ :: ss => InitStep.namesGlobalL P ss
def Stmt.namesGlobal (P : String → Bool) : Stmt → Bool
  | .expr e => Expr.namesGlobal P e
  | .init _ ⟨steps⟩ => InitStep.namesGlobalL P steps
  | .block _ ⟨body⟩ => Stmt.namesGlobalL P body
  | .ite c a b => Expr.namesGlobal P c || Stmt.namesGlobal P a || Stmt.namesGlobal P b
  | .while c s | .switch c s => Expr.namesGlobal P c || Stmt.namesGlobal P s
  | .doWhile s c => Stmt.namesGlobal P s || Expr.namesGlobal P c
  | .for c st s _ => Expr.namesGlobalO P c || Expr.namesGlobalO P st || Stmt.namesGlobal P s
  | .case _ _ s | .default s | .label _ s => Stmt.namesGlobal P s
  | .ret e => Expr.namesGlobalO P e
  | .goto _ | .break | .continue | .null | .vlaFree _ | .vmDecl _ | .vmStatic .. | .pragma _ => false
  | .vlaBound _ e | .vlaAlloc _ e _ => Expr.namesGlobal P e
  | .vlaExit _ j => Stmt.namesGlobal P j
  | .asm _ ⟨outs⟩ ⟨ins⟩ => Expr.namesGlobalL P outs || Expr.namesGlobalL P ins
def Stmt.namesGlobalL (P : String → Bool) : List Stmt → Bool
  | [] => false
  | s :: ss => Stmt.namesGlobal P s || Stmt.namesGlobalL P ss
end

/-! ## Traversal -/

mutual
/-- Fold `f` over every expression and `g` over every statement in `e`,
outermost first. -/
partial def foldE {σ : Type} (f : σ → Expr → σ) (g : σ → Stmt → σ) (acc : σ) (e : Expr) : σ :=
  let acc := f acc e
  let r := foldE f g
  match e.node with
  | .paren x | .sizeofExpr _ x => r acc x
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. => acc
  | .vlaSizeof _ x | .conv _ x _ _ | .unary _ _ x | .logNot x | .deref x _ | .addrOf x | .member x _ _
  | .bitField x _ _ | .complexPart _ x | .vaArg x | .incDec _ _ x _ _ _ | .ptrIncDec _ _ x _ => r acc x
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _ | .intPtrAddAssign a b _ _
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
    r (r acc a) b
  | .cond x a b | .vmPtrAdd x a b _ | .vmPtrDiff x a b | .vmPtrCompoundAssign x a b _ => r (r (r acc x) a) b
  | .call fn args _ => args.foldl r (r acc fn)
  | .builtin _ args _ _ => args.foldl r acc
  | .compoundLit _ steps => steps.foldl (foldI f g) acc
  | .stmtExpr _ body v =>
    let acc := body.foldl (foldS f g) acc
    match v with
    | some v => r acc v
    | none => acc
  | .atomicFence _ | .atomicSignalFence _ => acc
  | .atomicLoad x _ _ => r acc x
  | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _ => r (r acc a) b
  | .atomicCompareExchange a b d .. => r (r (r acc a) b) d

partial def foldI {σ : Type} (f : σ → Expr → σ) (g : σ → Stmt → σ) (acc : σ) : InitStep → σ
  | .store _ v => foldE f g acc v
  | _ => acc

partial def foldS {σ : Type} (f : σ → Expr → σ) (g : σ → Stmt → σ) (acc : σ) (s : Stmt) : σ :=
  let acc := g acc s
  let e := foldE f g
  let st := foldS f g
  match s with
  | .expr x => e acc x
  | .init _ steps => steps.foldl (foldI f g) acc
  | .block _ body => body.foldl st acc
  | .ite c t el => st (st (e acc c) t) el
  | .while c b | .doWhile b c => st (e acc c) b
  | .for c step b _ =>
    let acc := match c with
      | some c => e acc c
      | none => acc
    let acc := match step with
      | some x => e acc x
      | none => acc
    st acc b
  | .switch x b => st (e acc x) b
  | .case _ _ b | .default b | .label _ b | .vlaExit _ b => st acc b
  | .ret (some x) | .vlaBound _ x | .vlaAlloc _ x _ => e acc x
  | .asm _ outs ins => ins.foldl e (outs.foldl e acc)
  | _ => acc
end



end LeanCFrontend.TypedSource
