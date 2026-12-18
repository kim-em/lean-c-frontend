/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Elab.Fenv
import LeanCFrontend.Elab.VLA
import LeanCFrontend.TypedSource.Basic

/-!
# The passes over function bodies, on the typed source tree

Typing runs the `FENV_ACCESS` marking (`Elab/Fenv.lean`) and the placement
of the frees of `goto`s that leave variable length arrays (`Elab/VLA.lean`)
on the bodies it builds, which are typed source trees: these are those
passes, as they are for the AST, on `TypedSource`'s nodes (which look
through `paren` nodes). `--emit=c` uses the AST versions.
-/

namespace LeanCFrontend.Elab.TFenv

open LeanCFrontend.Ast (QualType CType ConvKind)
open LeanCFrontend.Ast.Fenv
open LeanCFrontend.TypedSource

/-- `Ast.Fenv.floatingConv` of an operand of type `src` that is not a
floating constant. -/
def floatingConvOf (kind : ConvKind) (src dst : CType) : Bool :=
  let valueConv := match kind with
    | .usualArith | .defaultArgPromotion | .assign | .cast | .toBool => true
    | _ => false
  valueConv && (floatingTy src || floatingTy dst) && !src.same dst

/-- `Ast.Fenv.floatingConv`, of a typed operand. -/
def floatingConvT (kind : ConvKind) (x : Expr) (dst : CType) : Bool :=
  let constToInt := match x.node, dst with
    | .floatConst _, .int _ | .floatConst _, .enum _ => true
    | _, _ => false
  floatingConvOf kind x.ty.ty dst && !constToInt

/-- The label of `offSentinel`. It is no C identifier, so no label of the
program has it. -/
def offLabel : String := Fenv.offLabel

/-- The first statement of a compound statement whose state is off, nested
in one whose state is on, until `mark` removes it. -/
def offSentinel : Stmt := .label offLabel .null

def isOffSentinel : Stmt → Bool
  | .label n .null => n == offLabel
  | _ => false

/-- The node with the flag set, if it is a floating-point operation
(`docs/AST.md`, *The floating-point environment*). -/
def flagNode (ty : QualType) : ExprNode → ExprNode
  | .conv k x c fe => .conv k x c (fe || floatingConvT k x ty.ty)
  | .arith op k a b fe => .arith op k a b (fe || floatingArith k)
  | .cmp op k a b fe => .cmp op k a b (fe || floatingCmp k)
  | .compoundAssign op k a b ct tc fc fe => .compoundAssign op k a b ct tc fc (fe || floatingArith k)
  | .incDec pre inc a k ct fe => .incDec pre inc a k ct (fe || floatingArith k)
  | .builtin b args n fe => .builtin b args n (fe || b.floatingOp)
  | .atomicRMW (.arith op k ct tc fc fe) o v old mo =>
    .atomicRMW (.arith op k ct tc fc (fe || floatingArith k)) o v old mo
  | n => n

/-- Whether `flagNode ty n` would set the flag: `n` is a floating-point
operation (`flagged (flagNode ty n)` is `flagged n || floatingOp ty n`),
answered without building the node. -/
def floatingOp (ty : QualType) : ExprNode → Bool
  | .conv k x _ _ => floatingConvT k x ty.ty
  | .arith _ k _ _ _ | .compoundAssign _ k _ _ _ _ _ _ | .incDec _ _ _ k _ _
  | .atomicRMW (.arith _ k _ _ _ _) .. => floatingArith k
  | .cmp _ k _ _ _ => floatingCmp k
  | .builtin b _ _ _ => b.floatingOp
  | _ => false

mutual
/-- Set the flag on the floating-point operations of an expression, but
for those of the statement expressions in it whose state is off. -/
partial def markE : Expr → Expr
  -- A conversion of `__builtin_expect`'s argument, flagged as the
  -- conversion node it lowers to, of an operand that is the call's
  -- argument, not a constant: a floating constant argument is not
  -- exempt (as before the split, when the operand was a placeholder).
  | .mk (.builtinCall n as un (.arg (some (k, c, fe)))) ty cat loc sp =>
    let as := as.map markE
    .mk (.builtinCall n as un (.arg (some (k, c, fe || as[0]?.any fun x => floatingConvOf k x.ty.ty ty.ty))))
      ty cat loc sp
  | .mk n ty cat loc sp => .mk (flagNode ty (markN n)) ty cat loc sp

partial def markN : ExprNode → ExprNode
  | .paren e ls => .paren (markE e) ls
  | .sizeofExpr o v => .sizeofExpr o (markE v)
  | .offsetof t ds xs v => .offsetof t ds xs (markE v)
  | .typesCompatible a b ab bb v => .typesCompatible a b ab bb (markE v)
  | .generic c x ts os i => .generic c (markE x) ts os i
  | .builtinCall n as un l => .builtinCall n (as.map markE) un
    (match l with
      | .expansion v => .expansion (markE v)
      | .atomic a => .atomic (markA a)
      | l => l)
  | .atomicCompound o l r a => .atomicCompound o l r (markA a)
  | .atomicOp a => .atomicOp (markA a)
  | .vlaSizeofExpr o sz ev => .vlaSizeofExpr (if ev then markE o else o) (markE sz) ev
  | n@(.var _) | n@(.intConst _) | n@(.floatConst _) | n@(.complexConst _ _) | n@(.stringLit _)
  | n@(.atomicFence _) | n@(.atomicSignalFence _) | n@(.sizeofType ..) | n@(.alignofType ..)
  | n@(.labelAddr ..) => n
  | .conv k e c fe => .conv k (markE e) c fe
  | .vlaSizeof t e => .vlaSizeof t (markE e)
  | .unary op k e => .unary op k (markE e)
  | .logNot e => .logNot (markE e)
  | .arith op k a b fe => .arith op k (markE a) (markE b) fe
  | .cmp op k a b fe => .cmp op k (markE a) (markE b) fe
  | .ptrAdd p i sz sub => .ptrAdd (markE p) (markE i) sz sub
  | .ptrDiff a b sz => .ptrDiff (markE a) (markE b) sz
  | .vmPtrAdd p i sz sub => .vmPtrAdd (markE p) (markE i) (markE sz) sub
  | .vmPtrDiff a b sz => .vmPtrDiff (markE a) (markE b) (markE sz)
  | .logAnd a b => .logAnd (markE a) (markE b)
  | .logOr a b => .logOr (markE a) (markE b)
  | .cond c a b => .cond (markE c) (markE a) (markE b)
  | .comma a b => .comma (markE a) (markE b)
  | .deref e s => .deref (markE e) s
  | .addrOf e => .addrOf (markE e)
  | .member e c i => .member (markE e) c i
  | .bitField e c i => .bitField (markE e) c i
  | .complexPart im e => .complexPart im (markE e)
  | .assign a b => .assign (markE a) (markE b)
  | .compoundAssign op k a b ct tc fc fe => .compoundAssign op k (markE a) (markE b) ct tc fc fe
  | .ptrCompoundAssign a i sz sub => .ptrCompoundAssign (markE a) (markE i) sz sub
  | .intPtrAddAssign a p sz fc => .intPtrAddAssign (markE a) (markE p) sz fc
  | .incDec pre inc e k ct fe => .incDec pre inc (markE e) k ct fe
  | .ptrIncDec pre inc e sz => .ptrIncDec pre inc (markE e) sz
  | .vmPtrCompoundAssign a i sz sub => .vmPtrCompoundAssign (markE a) (markE i) (markE sz) sub
  | .vmPtrIncDec pre inc e sz => .vmPtrIncDec pre inc (markE e) (markE sz)
  | .vlaBoundExpr b x r => .vlaBoundExpr b (markE x) (markE r)
  | .vmTypeName pre x => .vmTypeName (pre.map markS) (markE x)
  | .call fn args ft g => .call (markE fn) (args.map markE) ft g
  | .builtin b args n fe => .builtin b (args.map markE) n fe
  | .vaArg e => .vaArg (markE e)
  | .compoundLit n init d => .compoundLit n (markInit init) d
  | .stmtExpr sc body v =>
    if body[0]?.any isOffSentinel then .stmtExpr sc (body.extract 1 body.size) v
    else .stmtExpr sc (body.map markS) (v.map markE)
  | .atomicLoad o mo bf => .atomicLoad (markE o) mo bf
  | .atomicStore o v mo bf => .atomicStore (markE o) (markE v) mo bf
  | .atomicExchange o v mo bf => .atomicExchange (markE o) (markE v) mo bf
  | .atomicRMW op o v old mo => .atomicRMW op (markE o) (markE v) old mo
  | .atomicCompareExchange o e d w s f bf wb => .atomicCompareExchange (markE o) (markE e) (markE d) w s f bf wb

/-- `markE` on the operands of an atomic operation, and the flag on the
floating-point operation of a read-modify-write that lowering makes a
compare-exchange loop of (its update is the `compoundAssign` the flag
goes to, as `flagNode` sets it). -/
partial def markA (a : AtomicLowering) : AtomicLowering :=
  a.map markE (h := fun
    | .arith op k ct tc fc fe => .arith op k ct tc fc (fe || floatingArith k)
    | op => op)

partial def markStep : InitStep → InitStep
  | .store p v => .store p (markE v)
  | s => s

partial def markInit : Init → Init
  | .expr e k => .expr (markE e) k
  | .rangeValue t e k => .rangeValue t (markE e) k
  | .steps ss => .steps (ss.map markStep)
  | .array es => .array (es.map fun | .mk lo hi x => .mk lo hi (markInit x))
  | .struct ms => .struct (ms.map markInit)
  | .union i x => .union i (markInit x)
  | i => i

/-- Set the flag on the floating-point operations of a statement, but for
those of the compound statements in it whose state is off. -/
partial def markS : Stmt → Stmt
  | .expr e => .expr (markE e)
  | .init n steps => .init n (steps.map markStep)
  | .initObject n t i ts => .initObject n t (markInit i) ts
  | .block sc b =>
    if b[0]?.any isOffSentinel then .block sc (b.extract 1 b.size) else .block sc (b.map markS)
  | .seq b =>
    if b[0]?.any isOffSentinel then .seq (b.extract 1 b.size) else .seq (b.map markS)
  | .ite c t e => .ite (markE c) (markS t) (markS e)
  | .while c b => .while (markE c) (markS b)
  | .doWhile b c => .doWhile (markS b) (markE c)
  | .for c st b i => .for (c.map markE) (st.map markE) (markS b) i
  | .switch e b => .switch (markE e) (markS b)
  | .case lo hi s => .case lo hi (markS s)
  | .default s => .default (markS s)
  | .label n s => .label n (markS s)
  | .ret e => .ret (e.map markE)
  | .computedGoto e => .computedGoto (markE e)
  | .vlaBound b e d => .vlaBound b (markE e) d
  | .typeofOperand o v => .typeofOperand o (markE v)
  | .vlaAlloc x e al => .vlaAlloc x (markE e) al
  | .vlaExit ns j => .vlaExit ns (markS j)
  | .asm info outs ins => .asm info (outs.map markE) (ins.map markE)
  | s => s
end

/-- Set the flags in the statements of a compound statement (or function
body, or statement expression) whose state is on. -/
def mark (ss : Array Stmt) : Array Stmt := ss.map markS


end LeanCFrontend.Elab.TFenv

namespace LeanCFrontend.Elab.TVLA

open LeanCFrontend.TypedSource

/-- As `VLA.Live`. -/
abbrev Live := VLA.Live

/-- The scope after statement `s` of a body. -/
def after (live : Live) : Stmt → Live
  | .vlaBound b _ _ => (b, false) :: live
  | .vlaAlloc x _ _ | .vlaObject x .. => (x, true) :: live
  | .vmDecl x => (x, false) :: live
  | .vmStatic x _ => (x, false) :: live
  | _ => live

/-- Apply `g` to the body of every statement expression in an expression
(not inside the bodies themselves: `g` handles those), in evaluation-tree
order, and `ob` to the bound of every `vlaBoundExpr` (outside them). -/
partial def exprM {m : Type → Type} [Monad m] (g : Array Stmt → m (Array Stmt))
    (ob : String → m Unit := fun _ => pure ()) : Expr → m Expr
  | .mk n ty cat loc sp => return .mk (← nodeM g ob n) ty cat loc sp
where
  nodeM (g : Array Stmt → m (Array Stmt)) (ob : String → m Unit) : ExprNode → m ExprNode
    | .paren e ls => return .paren (← exprM g ob e) ls
    | .sizeofExpr o v => return .sizeofExpr o (← exprM g ob v)
    | .offsetof t ds xs v => return .offsetof t ds xs (← exprM g ob v)
    | .typesCompatible a b ab bb v => return .typesCompatible a b ab bb (← exprM g ob v)
    | .generic c x ts os i => return .generic c (← exprM g ob x) ts os i
    | .builtinCall n as un l => do
      let l : TypedSource.BuiltinLowering ← match l with
        | .expansion v => pure (.expansion (← exprM g ob v))
        | .atomic a => pure (.atomic (← a.mapM (exprM g ob)))
        | l => pure l
      return .builtinCall n (← as.mapM (exprM g ob)) un l
    | .atomicCompound o l r a => return .atomicCompound o l r (← a.mapM (exprM g ob))
    | .atomicOp a => return .atomicOp (← a.mapM (exprM g ob))
    | .vlaSizeofExpr o sz ev => do
      let o ← if ev then exprM g ob o else pure o
      return .vlaSizeofExpr o (← exprM g ob sz) ev
    | n@(.var _) | n@(.intConst _) | n@(.floatConst _) | n@(.complexConst _ _) | n@(.stringLit _)
    | n@(.atomicFence _) | n@(.atomicSignalFence _) | n@(.sizeofType ..) | n@(.alignofType ..)
    | n@(.labelAddr ..) => pure n
    | .conv k e c fa => return .conv k (← exprM g ob e) c fa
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
    | .vmTypeName pre x => do
      -- In the order of the `vlaBoundExpr`s and statement expressions
      -- that lowering makes of it.
      let mut out := #[]
      for s in pre do
        match s with
        | .vlaBound b e d => ob b; out := out.push (.vlaBound b (← exprM g ob e) d)
        | s => out := out ++ (← g #[s])
      return .vmTypeName out (← exprM g ob x)
    | .call fn args ft gen => return .call (← exprM g ob fn) (← args.mapM (exprM g ob)) ft gen
    | .builtin b args n fa => return .builtin b (← args.mapM (exprM g ob)) n fa
    | .vaArg e => return .vaArg (← exprM g ob e)
    | .compoundLit n init d => return .compoundLit n (← initM g ob init) d
    | .stmtExpr sc body v =>
      return .stmtExpr sc (← g body) (← v.mapM (exprM g ob))
    | .atomicLoad o mo bf => return .atomicLoad (← exprM g ob o) mo bf
    | .atomicStore o v mo bf => return .atomicStore (← exprM g ob o) (← exprM g ob v) mo bf
    | .atomicExchange o v mo bf => return .atomicExchange (← exprM g ob o) (← exprM g ob v) mo bf
    | .atomicRMW op o v old mo => return .atomicRMW op (← exprM g ob o) (← exprM g ob v) old mo
    | .atomicCompareExchange o e d w s f bf wb =>
      return .atomicCompareExchange (← exprM g ob o) (← exprM g ob e) (← exprM g ob d) w s f bf wb
  stepM (g : Array Stmt → m (Array Stmt)) (ob : String → m Unit) : InitStep → m InitStep
    | .store p v => return .store p (← exprM g ob v)
    | s => pure s
  initM (g : Array Stmt → m (Array Stmt)) (ob : String → m Unit) : Init → m Init
    | .expr e k => return .expr (← exprM g ob e) k
    | .rangeValue t e k => return .rangeValue t (← exprM g ob e) k
    | .steps ss => return .steps (← ss.mapM (stepM g ob))
    | .array es => return .array (← es.mapM fun | .mk lo hi x => return .mk lo hi (← initM g ob x))
    | .struct ms => return .struct (← ms.mapM (initM g ob))
    | .union i x => return .union i (← initM g ob x)
    | i => pure i

/-- Rewrite the statements of a body, threading the scope: `jump live s`
rewrites a `goto` (the only statement it is given) at scope `live`. -/
partial def stmtM {m : Type → Type} [Monad m] (onLabel : String → Live → m Unit)
    (onGoto : Live → String → m Stmt) (live : Live) : Stmt → m Stmt
  | .expr e => return .expr (← ex live e)
  | .init n steps => return .init n (← steps.mapM (exprM.stepM (body live) (fun _ => pure ())))
  | .initObject n t i ts => return .initObject n t (← exprM.initM (body live) (fun _ => pure ()) i) ts
  | .block sc b => return .block sc (← body live b)
  | .seq b => return .seq (← body live b)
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
  | .vlaBound b e d => return .vlaBound b (← ex live e) d
  | .typeofOperand o v => return .typeofOperand o (← ex live v)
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
      | .vlaBound b e _ => ob b; let _ ← exprM go ob e
      | .expr e | .typeofOperand _ e => let _ ← exprM go ob e
      | _ => pure ()
    return ss


end LeanCFrontend.Elab.TVLA
