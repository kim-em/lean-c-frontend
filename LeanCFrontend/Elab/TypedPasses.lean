/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Elab.Fenv
import LeanCFrontend.Elab.VLA
import LeanCFrontend.TypedSource.Same

/-!
# The passes over function bodies, on the typed source tree

Typing runs the `FENV_ACCESS` marking (`Elab/Fenv.lean`) on the bodies it
builds, which are typed source trees, and reads the bounds that statements
set (`TVLA.boundsIn`, as `VLA.boundsIn`): these are those passes, as they
are for the AST, on `TypedSource`'s nodes (which look through `paren`
nodes). `--emit=c` uses the AST versions. (Lowering frees the variable
length arrays that blocks and jumps leave, `TypedSource.LowerCtx`.)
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
  | .conv k x c fe rp => .conv k x c (fe || floatingConvT k x ty.ty) rp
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
  | .conv k x _ _ _ => floatingConvT k x ty.ty
  | .arith _ k _ _ _ | .compoundAssign _ k _ _ _ _ _ _ | .incDec _ _ _ k _ _
  | .atomicRMW (.arith _ k _ _ _ _) .. => floatingArith k
  | .cmp _ k _ _ _ => floatingCmp k
  | .builtin b _ _ _ => b.floatingOp
  | _ => false

mutual
/-- Set the flag on the floating-point operations of an expression, but
for those of the statement expressions in it whose state is off. -/
partial def markE (e : Expr) : Expr := markER [] e

/-- `markE`, in the lowering of an atomic compound assignment whose
operands as written give the images made of them (`ru`, `Reuse`, #658). -/
partial def markER (ru : Reuse) (e : Expr) : Expr :=
  match ru.find? e with
  | some e' => e'
  | none =>
  match e with
  -- A conversion of `__builtin_expect`'s argument, flagged as the
  -- conversion node it lowers to, of an operand that is the call's
  -- argument, not a constant: a floating constant argument is not
  -- exempt (as before the split, when the operand was a placeholder).
  | .mk (.builtinCall n as un (.arg (some (k, c, fe)))) ty cat loc sp =>
    let as := as.map (markER ru)
    .mk (.builtinCall n as un (.arg (some (k, c, fe || as[0]?.any fun x => floatingConvOf k x.ty.ty ty.ty))))
      ty cat loc sp
  | .mk (.builtinCall n as un (.sequencedArg (some (k, c, fe)) t)) ty cat loc sp =>
    let as := as.map (markER ru)
    .mk (.builtinCall n as un
        (.sequencedArg (some (k, c, fe || as[0]?.any fun x => floatingConvOf k x.ty.ty ty.ty)) t))
      ty cat loc sp
  | .mk n ty cat loc sp => .mk (flagNode ty (markN ru n)) ty cat loc sp

partial def markN (ru : Reuse) : ExprNode → ExprNode
  | .paren e ls => .paren (markER ru e) ls
  | .sizeofExpr o v => .sizeofExpr o (markER ru v)
  | .offsetof t ds xs v => .offsetof t ds xs (markER ru v)
  | .typesCompatible a b ab bb v => .typesCompatible a b ab bb (markER ru v)
  | .alignofExpr o v => .alignofExpr o (markER ru v)
  | .unevaluatedBounds bs x => .unevaluatedBounds bs (markER ru x)
  | .folded w v => .folded w (markER ru v)
  | .foldedArgs as x => .foldedArgs as (markER ru x)
  | .extension x => .extension (markER ru x)
  | .plus x => .plus (markER ru x)
  | .calleeWrappers ws x => .calleeWrappers ws (markER ru x)
  | .staticCompoundLit x => .staticCompoundLit (markER ru x)
  | .realImag i x => .realImag i (markER ru x)
  | .generic c x ts os i => .generic c (markER ru x) ts os i
  | .builtinCall n as un l => .builtinCall n (as.map (markER ru)) un
    (match l with
      | .atomic a => .atomic (markA ru a)
      | l => l)
  -- (The operands, then the lowering, which holds them again: each once,
  -- and the operands as written marked as their places in it are, #658.)
  | .atomicCompound o l r a =>
    let l' := markER ru l
    let r' := r.map (markER ru)
    .atomicCompound o l' r' (markA (.ofCompound l l' r r') a)
  | .atomicOp a => .atomicOp (markA ru a)
  | .vlaSizeofExpr o sz ev => .vlaSizeofExpr (if ev then markER ru o else o) (markER ru sz) ev
  | n@(.var _) | n@(.intConst _) | n@(.enumConst ..) | n@(.floatConst _) | n@(.complexConst _ _) | n@(.stringLit _)
  | n@(.atomicFence _) | n@(.atomicSignalFence _) | n@(.sizeofType ..) | n@(.alignofType ..)
  | n@(.labelAddr ..) => n
  | .conv k e c fe rp => .conv k (markER ru e) c fe rp
  | .vlaSizeof t e => .vlaSizeof t (markER ru e)
  | .unary op k e => .unary op k (markER ru e)
  | .logNot e => .logNot (markER ru e)
  | .arith op k a b fe => .arith op k (markER ru a) (markER ru b) fe
  | .cmp op k a b fe => .cmp op k (markER ru a) (markER ru b) fe
  | .ptrAdd p i sz sub => .ptrAdd (markER ru p) (markER ru i) sz sub
  | .ptrDiff a b sz => .ptrDiff (markER ru a) (markER ru b) sz
  | .vmPtrAdd p i sz sub => .vmPtrAdd (markER ru p) (markER ru i) (markER ru sz) sub
  | .vmPtrDiff a b sz => .vmPtrDiff (markER ru a) (markER ru b) (markER ru sz)
  | .logAnd a b => .logAnd (markER ru a) (markER ru b)
  | .logOr a b => .logOr (markER ru a) (markER ru b)
  | .cond c a b => .cond (markER ru c) (markER ru a) (markER ru b)
  | .comma a b => .comma (markER ru a) (markER ru b)
  | .deref e s => .deref (markER ru e) s
  | .addrOf e => .addrOf (markER ru e)
  | .member e c i => .member (markER ru e) c i
  | .bitField e c i => .bitField (markER ru e) c i
  | .complexPart im e => .complexPart im (markER ru e)
  | .assign a b => .assign (markER ru a) (markER ru b)
  | .compoundAssign op k a b ct tc fc fe => .compoundAssign op k (markER ru a) (markER ru b) ct tc fc fe
  | .ptrCompoundAssign a i sz sub => .ptrCompoundAssign (markER ru a) (markER ru i) sz sub
  | .intPtrAddAssign a p sz fc => .intPtrAddAssign (markER ru a) (markER ru p) sz fc
  | .incDec pre inc e k ct fe => .incDec pre inc (markER ru e) k ct fe
  | .ptrIncDec pre inc e sz => .ptrIncDec pre inc (markER ru e) sz
  | .vmPtrCompoundAssign a i sz sub => .vmPtrCompoundAssign (markER ru a) (markER ru i) (markER ru sz) sub
  | .vmPtrIncDec pre inc e sz => .vmPtrIncDec pre inc (markER ru e) (markER ru sz)
  | .vlaBoundExpr b x r => .vlaBoundExpr b (markER ru x) (markER ru r)
  | .vmTypeName pre x => .vmTypeName (pre.map markS) (markER ru x)
  | .call fn args ft g => .call (markER ru fn) (args.map (markER ru)) ft g
  | .builtin b args n fe => .builtin b (args.map (markER ru)) n fe
  | .vaArg e => .vaArg (markER ru e)
  | .compoundLit n init d => .compoundLit n (markInit init) d
  | .stmtExpr sc body v =>
    if body[0]?.any isOffSentinel then .stmtExpr sc (body.extract 1 body.size) v
    else .stmtExpr sc (body.map markS) (v.map (markER ru))
  | .stmtExprValue e d after => .stmtExprValue (markER ru e) d (after.map markS)
  | .vaListCopy e d => .vaListCopy (markER ru e) d
  | .atomicLoad o mo bf => .atomicLoad (markER ru o) mo bf
  | .atomicStore o v mo bf => .atomicStore (markER ru o) (markER ru v) mo bf
  | .atomicExchange o v mo bf => .atomicExchange (markER ru o) (markER ru v) mo bf
  | .atomicRMW op o v old mo => .atomicRMW op (markER ru o) (markER ru v) old mo
  | .atomicCompareExchange o e d w s f bf wb => .atomicCompareExchange (markER ru o) (markER ru e) (markER ru d) w s f bf wb

/-- `markE` on the operands of an atomic operation, and the flag on the
floating-point operation of a read-modify-write that lowering makes a
compare-exchange loop of (its update is the `compoundAssign` the flag
goes to, as `flagNode` sets it). -/
partial def markA (ru : Reuse) (a : AtomicLowering) : AtomicLowering :=
  a.map (markER ru) (h := fun
    | .arith op k ct tc fc fe => .arith op k ct tc fc (fe || floatingArith k)
    | op => op)

partial def markStep : InitStep → InitStep
  | .store p v => .store p (markE v)
  | s => s

partial def markInit (i : Init) : Init := i.map markE markStep

/-- Set the flag on the floating-point operations of a statement, but for
those of the compound statements in it whose state is off. -/
partial def markS : Stmt → Stmt
  | .expr e => .expr (markE e)
  | .init n steps => .init n (steps.map markStep)
  | .initObject n t i => .initObject n t (markInit i)
  | .block sc b =>
    if b[0]?.any isOffSentinel then .block sc (b.extract 1 b.size) else .block sc (b.map markS)
  | .seq b =>
    if b[0]?.any isOffSentinel then .seq (b.extract 1 b.size) else .seq (b.map markS)
  | .ite c t e => .ite (markE c) (markS t) (e.map markS)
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
  | .asm info outs ins => .asm info (outs.map markE) (ins.map markE)
  | s => s
end

/-- Set the flags in the statements of a compound statement (or function
body, or statement expression) whose state is on. -/
def mark (ss : Array Stmt) : Array Stmt := ss.map markS


end LeanCFrontend.Elab.TFenv

namespace LeanCFrontend.Elab.TVLA

open LeanCFrontend.TypedSource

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
    | .alignofExpr o v => return .alignofExpr o (← exprM g ob v)
    | .unevaluatedBounds bs x => return .unevaluatedBounds bs (← exprM g ob x)
    | .folded w v => return .folded w (← exprM g ob v)
    | .foldedArgs as x => return .foldedArgs as (← exprM g ob x)
    | .extension x => return .extension (← exprM g ob x)
    | .plus x => return .plus (← exprM g ob x)
    | .calleeWrappers ws x => return .calleeWrappers ws (← exprM g ob x)
    | .staticCompoundLit x => return .staticCompoundLit (← exprM g ob x)
    | .realImag i x => return .realImag i (← exprM g ob x)
    | .generic c x ts os i => return .generic c (← exprM g ob x) ts os i
    | .builtinCall n as un l => do
      let l : TypedSource.BuiltinLowering ← match l with
        | .atomic a => pure (.atomic (← a.mapM (exprM g ob)))
        | l => pure l
      return .builtinCall n (← as.mapM (exprM g ob)) un l
    | .atomicCompound o l r a => return .atomicCompound o l r (← a.mapM (exprM g ob))
    | .atomicOp a => return .atomicOp (← a.mapM (exprM g ob))
    | .vlaSizeofExpr o sz ev => do
      let o ← if ev then exprM g ob o else pure o
      return .vlaSizeofExpr o (← exprM g ob sz) ev
    | n@(.var _) | n@(.intConst _) | n@(.enumConst ..) | n@(.floatConst _) | n@(.complexConst _ _) | n@(.stringLit _)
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
    -- (Of the body: lowering ends it with the temporary's initialisation.)
    | .stmtExprValue e d after => do
      let e ← match ← g #[.init d.name #[.store #[] e]] with
        | #[.init _ #[.store _ e']] => pure e'
        | _ => pure e
      return .stmtExprValue e d (← g after)
    | .vaListCopy e d => return .vaListCopy (← exprM g ob e) d
    | .atomicLoad o mo bf => return .atomicLoad (← exprM g ob o) mo bf
    | .atomicStore o v mo bf => return .atomicStore (← exprM g ob o) (← exprM g ob v) mo bf
    | .atomicExchange o v mo bf => return .atomicExchange (← exprM g ob o) (← exprM g ob v) mo bf
    | .atomicRMW op o v old mo => return .atomicRMW op (← exprM g ob o) (← exprM g ob v) old mo
    | .atomicCompareExchange o e d w s f bf wb =>
      return .atomicCompareExchange (← exprM g ob o) (← exprM g ob e) (← exprM g ob d) w s f bf wb
  stepM (g : Array Stmt → m (Array Stmt)) (ob : String → m Unit) : InitStep → m InitStep
    | .store p v => return .store p (← exprM g ob v)
    | s => pure s
  initM (g : Array Stmt → m (Array Stmt)) (ob : String → m Unit) (i : Init) : m Init :=
    -- (What lowering evaluates: not the items later ones override.)
    i.mapM (exprM g ob) (stepM g ob) (live := true)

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
