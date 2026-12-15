/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import Std.Data.HashMap
import CFrontend.Ast.Program

/-!
# The frees of `goto`s that leave variable length arrays

A `goto` that leaves the scope of variable length arrays frees them
(`Stmt.vlaExit`, `docs/AST.md`, *Variably modified types*). A forward
`goto` is elaborated before its label, so which arrays it leaves is known
only at the end of the function body. This pass then wraps each such `goto`
in its `vlaExit`.

It follows the scopes of variably modified declarations as `docs/AST.md`
defines them (and as the `WellTyped` judgement does): a `vlaBound` or
`vlaAlloc` statement of a block's (or statement expression's) body begins
the scope of its declaration, which lasts to the end of that body. The
elaborator has already rejected every jump into such a scope.
-/

namespace CFrontend.Elab.VLA

open CFrontend.Ast

/-- The variably modified declarations in scope, innermost first, each
marked when it is a variable length array object. -/
abbrev Live := List (String × Bool)

/-- The scope after statement `s` of a body. -/
def after (live : Live) : Stmt → Live
  | .vlaBound b _ => (b, false) :: live
  | .vlaAlloc x _ _ => (x, true) :: live
  | .vmDecl x => (x, false) :: live
  | .vmStatic x _ => (x, false) :: live
  | _ => live

/-- Apply `g` to the body of every statement expression in an expression
(not inside the bodies themselves: `g` handles those), in evaluation-tree
order. -/
partial def exprM {m : Type → Type} [Monad m] (g : Array Stmt → m (Array Stmt)) : Expr → m Expr
  | .mk n ty cat loc => return .mk (← nodeM g n) ty cat loc
where
  nodeM (g : Array Stmt → m (Array Stmt)) : ExprNode → m ExprNode
    | n@(.var _) | n@(.intConst _) | n@(.floatConst _) | n@(.complexConst _ _) | n@(.stringLit _)
    | n@(.atomicFence _) | n@(.atomicSignalFence _) | n@(.sizeofType ..) | n@(.alignofType ..) => pure n
    | .conv k e c fa => return .conv k (← exprM g e) c fa
    | .vlaSizeof t e => return .vlaSizeof t (← exprM g e)
    | .unary op k e => return .unary op k (← exprM g e)
    | .logNot e => return .logNot (← exprM g e)
    | .arith op k a b fa => return .arith op k (← exprM g a) (← exprM g b) fa
    | .cmp op k a b fa => return .cmp op k (← exprM g a) (← exprM g b) fa
    | .ptrAdd p i sz sub => return .ptrAdd (← exprM g p) (← exprM g i) sz sub
    | .ptrDiff a b sz => return .ptrDiff (← exprM g a) (← exprM g b) sz
    | .vmPtrAdd p i sz sub => return .vmPtrAdd (← exprM g p) (← exprM g i) (← exprM g sz) sub
    | .vmPtrDiff a b sz => return .vmPtrDiff (← exprM g a) (← exprM g b) (← exprM g sz)
    | .logAnd a b => return .logAnd (← exprM g a) (← exprM g b)
    | .logOr a b => return .logOr (← exprM g a) (← exprM g b)
    | .cond c a b => return .cond (← exprM g c) (← exprM g a) (← exprM g b)
    | .comma a b => return .comma (← exprM g a) (← exprM g b)
    | .deref e sb => return .deref (← exprM g e) sb
    | .addrOf e => return .addrOf (← exprM g e)
    | .member e c i => return .member (← exprM g e) c i
    | .bitField e c i => return .bitField (← exprM g e) c i
    | .complexPart im e => return .complexPart im (← exprM g e)
    | .assign a b => return .assign (← exprM g a) (← exprM g b)
    | .compoundAssign op k a b ct ck bk fa => return .compoundAssign op k (← exprM g a) (← exprM g b) ct ck bk fa
    | .ptrCompoundAssign a i sz sub => return .ptrCompoundAssign (← exprM g a) (← exprM g i) sz sub
    | .intPtrAddAssign a p sz fc => return .intPtrAddAssign (← exprM g a) (← exprM g p) sz fc
    | .incDec pre inc e k ct fa => return .incDec pre inc (← exprM g e) k ct fa
    | .ptrIncDec pre inc e sz => return .ptrIncDec pre inc (← exprM g e) sz
    | .call fn args ft => return .call (← exprM g fn) (← args.mapM (exprM g)) ft
    | .builtin b args n fa => return .builtin b (← args.mapM (exprM g)) n fa
    | .vaArg e => return .vaArg (← exprM g e)
    | .compoundLit n steps => return .compoundLit n (← steps.mapM (stepM g))
    | .stmtExpr ls body v =>
      return .stmtExpr ls (← g body) (← v.mapM (exprM g))
    | .atomicLoad o mo => return .atomicLoad (← exprM g o) mo
    | .atomicStore o v mo => return .atomicStore (← exprM g o) (← exprM g v) mo
    | .atomicExchange o v mo => return .atomicExchange (← exprM g o) (← exprM g v) mo
    | .atomicRMW op o v old mo => return .atomicRMW op (← exprM g o) (← exprM g v) old mo
    | .atomicCompareExchange o e d w s f =>
      return .atomicCompareExchange (← exprM g o) (← exprM g e) (← exprM g d) w s f
  stepM (g : Array Stmt → m (Array Stmt)) : InitStep → m InitStep
    | .store p v => return .store p (← exprM g v)
    | s => pure s

/-- Rewrite the statements of a body, threading the scope: `jump live s`
rewrites a `goto` (the only statement it is given) at scope `live`. -/
partial def stmtM {m : Type → Type} [Monad m] (onLabel : String → Live → m Unit)
    (onGoto : Live → String → m Stmt) (live : Live) : Stmt → m Stmt
  | .expr e => return .expr (← ex live e)
  | .init n steps => return .init n (← steps.mapM (exprM.stepM (body live)))
  | .block ls b => return .block ls (← body live b)
  | .ite c t e => return .ite (← ex live c) (← stmtM onLabel onGoto live t) (← stmtM onLabel onGoto live e)
  | .while c b => return .while (← ex live c) (← stmtM onLabel onGoto live b)
  | .doWhile b c => return .doWhile (← stmtM onLabel onGoto live b) (← ex live c)
  | .for c st b i =>
    return .for (← c.mapM (ex live)) (← st.mapM (ex live)) (← stmtM onLabel onGoto live b) i
  | .switch e b => return .switch (← ex live e) (← stmtM onLabel onGoto live b)
  | .case lo hi s => return .case lo hi (← stmtM onLabel onGoto live s)
  | .default s => return .default (← stmtM onLabel onGoto live s)
  | .label n s => do onLabel n live; return .label n (← stmtM onLabel onGoto live s)
  | .goto n => onGoto live n
  | .ret e => return .ret (← e.mapM (ex live))
  | .vlaBound b e => return .vlaBound b (← ex live e)
  | .vlaAlloc x e al => return .vlaAlloc x (← ex live e) al
  | .vlaExit ns j => return .vlaExit ns (← stmtM onLabel onGoto live j)
  | s => pure s
where
  ex (live : Live) (e : Expr) : m Expr := exprM (body live) e
  body (live : Live) (ss : Array Stmt) : m (Array Stmt) := do
    let mut out := #[]
    let mut l := live
    for s in ss do
      out := out.push (← stmtM onLabel onGoto l s)
      l := after l s
    return out

/-- The scope at each label of a function body. -/
def labelLives (body : Stmt) : Std.HashMap String Live :=
  let r : StateM (Std.HashMap String Live) Stmt :=
    stmtM (fun n l => modify (·.insert n l)) (fun _ n => pure (.goto n)) [] body
  (r.run {}).2

/-- Wrap every `goto` that leaves variable length arrays in a `vlaExit`
freeing them, innermost first. -/
def placeGotoFrees (body : Stmt) : Stmt :=
  let labels := labelLives body
  let onGoto (live : Live) (n : String) : Id Stmt :=
    let target := labels.getD n []
    let frees := ((live.take (live.length - target.length)).filter (·.2)).toArray.map (·.1)
    if frees.isEmpty then .goto n else .vlaExit frees (.goto n)
  Id.run (stmtM (fun _ _ => pure ()) onGoto [] body)

/-- The bounds that statements set, in them and in the statement
expressions inside their expressions. -/
partial def boundsIn (ss : Array Stmt) : Std.HashSet String :=
  (go ss).run {} |>.2
where
  go (ss : Array Stmt) : StateM (Std.HashSet String) (Array Stmt) := do
    for s in ss do
      match s with
      | .vlaBound b e => modify (·.insert b); let _ ← exprM go e
      | .expr e => let _ ← exprM go e
      | _ => pure ()
    return ss

end CFrontend.Elab.VLA
