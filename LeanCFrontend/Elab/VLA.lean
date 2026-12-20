/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import Std.Data.HashMap
import LeanCFrontend.Ast.Program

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

namespace LeanCFrontend.Elab.VLA

open LeanCFrontend.Ast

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
order, and `ob` to the bound of every `vlaBoundExpr` (outside them). -/
partial def exprM {m : Type → Type} [Monad m] (g : Array Stmt → m (Array Stmt))
    (ob : String → m Unit := fun _ => pure ()) : Expr → m Expr
  | .mk n ty cat loc => return .mk (← nodeM g ob n) ty cat loc
where
  nodeM (g : Array Stmt → m (Array Stmt)) (ob : String → m Unit) : ExprNode → m ExprNode
    | n@(.var _) | n@(.intConst _) | n@(.floatConst _) | n@(.complexConst _ _) | n@(.stringLit _)
    | n@(.atomicFence _) | n@(.atomicSignalFence _) | n@(.sizeofType ..) | n@(.alignofType ..)
    | n@(.labelAddr ..) => pure n
    | .conv k e c fa rp => return .conv k (← exprM g ob e) c fa rp
    | .vlaSizeof t e => return .vlaSizeof t (← exprM g ob e)
    | .unary op k e => return .unary op k (← exprM g ob e)
    | .logNot e => return .logNot (← exprM g ob e)
    | .arith op k a b fa => return .arith op k (← exprM g ob a) (← exprM g ob b) fa
    | .cmp op k a b fa => return .cmp op k (← exprM g ob a) (← exprM g ob b) fa
    | .ptrAdd p i sz sub => return .ptrAdd (← exprM g ob p) (← exprM g ob i) sz sub
    | .ptrDiff a b sz => return .ptrDiff (← exprM g ob a) (← exprM g ob b) sz
    | .vmPtrAdd p i sz sub => return .vmPtrAdd (← exprM g ob p) (← exprM g ob i) (← exprM g ob sz) sub
    | .vmPtrDiff a b sz => return .vmPtrDiff (← exprM g ob a) (← exprM g ob b) (← exprM g ob sz)
    | .logAnd a b => return .logAnd (← exprM g ob a) (← exprM g ob b)
    | .logOr a b => return .logOr (← exprM g ob a) (← exprM g ob b)
    | .cond c a b => return .cond (← exprM g ob c) (← exprM g ob a) (← exprM g ob b)
    | .comma a b => return .comma (← exprM g ob a) (← exprM g ob b)
    | .deref e sb => return .deref (← exprM g ob e) sb
    | .addrOf e => return .addrOf (← exprM g ob e)
    | .member e c i => return .member (← exprM g ob e) c i
    | .bitField e c i => return .bitField (← exprM g ob e) c i
    | .complexPart im e => return .complexPart im (← exprM g ob e)
    | .assign a b => return .assign (← exprM g ob a) (← exprM g ob b)
    | .compoundAssign op k a b ct ck bk fa => return .compoundAssign op k (← exprM g ob a) (← exprM g ob b) ct ck bk fa
    | .ptrCompoundAssign a i sz sub => return .ptrCompoundAssign (← exprM g ob a) (← exprM g ob i) sz sub
    | .intPtrAddAssign a p sz fc => return .intPtrAddAssign (← exprM g ob a) (← exprM g ob p) sz fc
    | .incDec pre inc e k ct fa => return .incDec pre inc (← exprM g ob e) k ct fa
    | .ptrIncDec pre inc e sz => return .ptrIncDec pre inc (← exprM g ob e) sz
    | .vmPtrCompoundAssign a i sz sub =>
      return .vmPtrCompoundAssign (← exprM g ob a) (← exprM g ob i) (← exprM g ob sz) sub
    | .vmPtrIncDec pre inc e sz => return .vmPtrIncDec pre inc (← exprM g ob e) (← exprM g ob sz)
    | .vlaBoundExpr b x r => do ob b; return .vlaBoundExpr b (← exprM g ob x) (← exprM g ob r)
    | .call fn args ft gen => return .call (← exprM g ob fn) (← args.mapM (exprM g ob)) ft gen
    | .builtin b args n fa => return .builtin b (← args.mapM (exprM g ob)) n fa
    | .vaArg e => return .vaArg (← exprM g ob e)
    | .compoundLit n steps => return .compoundLit n (← steps.mapM (stepM g ob))
    | .stmtExpr ls body v =>
      return .stmtExpr ls (← g body) (← v.mapM (exprM g ob))
    | .atomicLoad o mo bf => return .atomicLoad (← exprM g ob o) mo bf
    | .atomicStore o v mo bf => return .atomicStore (← exprM g ob o) (← exprM g ob v) mo bf
    | .atomicExchange o v mo bf => return .atomicExchange (← exprM g ob o) (← exprM g ob v) mo bf
    | .atomicRMW op o v old mo => return .atomicRMW op (← exprM g ob o) (← exprM g ob v) old mo
    | .atomicCompareExchange o e d w s f bf wb =>
      return .atomicCompareExchange (← exprM g ob o) (← exprM g ob e) (← exprM g ob d) w s f bf wb
  stepM (g : Array Stmt → m (Array Stmt)) (ob : String → m Unit) : InitStep → m InitStep
    | .store p v => return .store p (← exprM g ob v)
    | s => pure s

/-- Rewrite the statements of a body, threading the scope: `jump live s`
rewrites a `goto` (the only statement it is given) at scope `live`. -/
partial def stmtM {m : Type → Type} [Monad m] (onLabel : String → Live → m Unit)
    (onGoto : Live → String → m Stmt) (live : Live) : Stmt → m Stmt
  | .expr e => return .expr (← ex live e)
  | .init n steps => return .init n (← steps.mapM (exprM.stepM (body live) (fun _ => pure ())))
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
  | .computedGoto e => return .computedGoto (← ex live e)
  | .vlaBound b e => return .vlaBound b (← ex live e)
  | .vlaAlloc x e al => return .vlaAlloc x (← ex live e) al
  | .vlaExit ns j => return .vlaExit ns (← stmtM onLabel onGoto live j)
  | .asm info outs ins => return .asm info (← outs.mapM (ex live)) (← ins.mapM (ex live))
  | s => pure s
where
  ex (live : Live) (e : Expr) : m Expr := exprM (body live) (fun _ => pure ()) e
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

/-- The bounds that statements set, in them, in the `vlaBoundExpr`s of
their expressions and in the statement expressions inside those. -/
partial def boundsIn (ss : Array Stmt) : Std.HashSet String :=
  (go ss).run {} |>.2
where
  go (ss : Array Stmt) : StateM (Std.HashSet String) (Array Stmt) := do
    let ob (b : String) : StateM (Std.HashSet String) Unit := modify (·.insert b)
    for s in ss do
      match s with
      | .vlaBound b e => ob b; let _ ← exprM go ob e
      | .expr e => let _ ← exprM go ob e
      | _ => pure ()
    return ss

/-- Whether two size expressions (the canonical sizes of `vlaSizeof`,
`docs/AST.md`) are the same, up to source positions. -/
partial def sameSize (a b : Expr) : Bool :=
  a.ty == b.ty && match a.node, b.node with
  | .intConst x, .intConst y => x == y
  | .sizeofType t x _, .sizeofType t' y _ => t == t' && x == y
  | .var x, .var y => x == y
  | .conv k x _ _ _, .conv k' y _ _ _ => k == k' && sameSize x y
  | .arith op k x y _, .arith op' k' x' y' _ => op == op' && k == k' && sameSize x x' && sameSize y y'
  | _, _ => false

/-- The parameter bound whose dimension a bound's expression computes, as
`sizeof (*(0 ? p : 0)) / sizeof (*(*(0 ? p : 0)))` elaborates (`Emit.dimOf`; a
named pointer's `sizeof (*p)` reads `p`, a comma before the size, #219): the division of a size
that reads the bound (a `vlaSizeof` of it), `pb * E`, by the element's size
`E` (a `sizeofType` of its value when constant, a `vlaSizeof` of `E`
otherwise), so that the quotient is the bound's value. Another divisor
(`sizeof *p / 2`) is the program's own expression (#198). -/
def dimQuotient (e : Expr) : Option String :=
  -- (`et`: the element type, from the dividend's operand, when known.)
  let elemIs (et : Option QualType) (elem d : Expr) : Bool :=
    match elem.node, d.node with
    | .intConst v, .sizeofType t w _ => v == (w : Int) && (et.map (·.ty.same t.ty)).getD true
    | _, .vlaSizeof t s => sameSize elem s && (et.map (·.ty.same t.ty)).getD true
    | _, _ => false
  let size (et : Option QualType) (x d : Expr) : Option String :=
    match x.node with
    | .arith .mul _ (.mk (.conv .lvalue (.mk (.var (.local pb)) _ _ _) _ _ _) _ _ _) elem _ =>
      if elemIs et elem d then some pb else none
    | _ => none
  match e.node with
  | .arith .div _ (.mk (.vlaSizeof t x) _ _ _) d _ =>
    match t.ty with
    | .array et _ => size (some et) x d
    | _ => none
  | .arith .div _ x d _ => size none x d
  | _ => none

/-- An lvalue designated through a null pointer constant only: `*(0 ? x :
0)` and, from it, `(D)[0]` and `*(0 ? D : 0)` (`x` and `D` in the branch
that is not evaluated). Evaluating it reads nothing; `--emit=c` prints
`__typeof__` of such a designator for a bound that a later parameter
shares with an earlier one. -/
partial def nullDesignator (e : Expr) : Bool :=
  match e.node with
  | .deref p _ => nullPtr p
  | _ => false
where
  nullPtr (p : Expr) : Bool :=
    match p.node with
    | .conv .arrayDecay x _ _ _ => nullDesignator x
    | .ptrAdd a i _ _ | .vmPtrAdd a i _ _ => (i.node matches .intConst 0) && nullPtr a
    | .cond c _ z =>
      (c.node matches .intConst 0) && (z.node matches .conv .nullToPointer (.mk (.intConst 0) _ _ _) _ _ _)
    | _ => false

end LeanCFrontend.Elab.VLA
