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

/-- Whether a variable length array type has a hidden bound `b` with
`P b` (one its size reads, `vlaSizeAst`). -/
def typeNamesBound (P : String → Bool) : Ast.CType → Bool
  | .array (.mk e _ _) n => (match n with | .variable b => P b | _ => false) || typeNamesBound P e
  | _ => false

mutual
/-- Whether an expression names a local `n` with `P n` anywhere in it
(statement expressions and compound literals included). -/
def Expr.namesLocal (P : String → Bool) : Expr → Bool
  | .mk n _ _ _ _ => ExprNode.namesLocal P n
def ExprNode.namesLocal (P : String → Bool) : ExprNode → Bool
  | .paren e _ | .sizeofExpr _ e | .offsetof _ _ _ e | .typesCompatible _ _ _ _ e | .generic _ e _ _ _
  | .alignofExpr _ e | .unevaluatedBounds _ e | .folded _ e | .foldedArgs _ e | .extension e | .plus e
  | .calleeWrappers _ e | .staticCompoundLit e | .realImag _ e =>
    Expr.namesLocal P e
  -- (The object, the operand and the operation.)
  | .atomicCompound _ l r a => Expr.namesLocal P l || Expr.namesLocalO P r || AtomicLowering.namesLocal P a
  | .atomicOp a => AtomicLowering.namesLocal P a
  -- (The evaluated arguments, and the rest of the value.)
  | .builtinCall _ ⟨args⟩ _ (.atomic a) => Expr.namesLocalL P args || AtomicLowering.namesLocal P a
  | .builtinCall _ ⟨args⟩ _ _ => Expr.namesLocalL P args
  | .vlaSizeofExpr x sz ev => (ev && Expr.namesLocal P x) || Expr.namesLocal P sz
  | .var (.local n) => P n
  | .var _ | .intConst _ | .enumConst .. | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .labelAddr .. => false
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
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
  | .call f ⟨args⟩ _ _ => Expr.namesLocal P f || Expr.namesLocalL P args
  | .builtin _ ⟨args⟩ _ _ => Expr.namesLocalL P args
  | .compoundLit _ init _ => Init.namesLocal P init
  | .stmtExpr _ ⟨body⟩ v => Stmt.namesLocalL P body || Expr.namesLocalO P v
  -- (The value, and the temporary lowering reads it from.)
  | .stmtExprValue e d ⟨after⟩ => Expr.namesLocal P e || P d.name || Stmt.namesLocalL P after
  | .vaListCopy e _ => Expr.namesLocal P e
  | .vmTypeName ⟨pre⟩ x => Stmt.namesLocalL P pre || Expr.namesLocal P x
/-- (`AtomicLowering`: its operands, and its temporaries.) -/
def AtomicLowering.namesLocal (P : String → Bool) : AtomicLowering → Bool
  | .native e => Expr.namesLocal P e
  | .libCall f ⟨args⟩ => false || Expr.namesLocalL P args
  | .load f p _ o t => false || P t.name || Expr.namesLocal P p || AtomicOrder.namesLocal P o
  | .store f p v _ o t _ => false || P t.name || Expr.namesLocal P p || Expr.namesLocal P v ||
    AtomicOrder.namesLocal P o
  | .exchange f p v _ o t1 t2 => false || P t1.name || P t2.name || Expr.namesLocal P p || Expr.namesLocal P v ||
    AtomicOrder.namesLocal P o
  | .compareExchange f p e d _ so fo t => false || P t.name || Expr.namesLocal P p || Expr.namesLocal P e ||
    Expr.namesLocal P d || AtomicOrder.namesLocal P so || AtomicOrder.namesLocal P fo
  | .rmwLoop l c _ obj v _ o _ _ ot pt vt t1 t2 => false || ot.any (P ·.name) || pt.any (P ·.name) || vt.any (P ·.name) || P t1.name ||
    P t2.name ||
    Expr.namesLocal P obj || Expr.namesLocal P v || AtomicOrder.namesLocal P o
  | .syncCas obj old new _ t lib => P t.name || (lib.any fun (_, _, t2) => P t2.name) ||
    Expr.namesLocal P obj || Expr.namesLocal P old || Expr.namesLocal P new
  | .syncValLoop l c p d _ dt v eq => false || dt.any (P ·.name) || P v.name || Expr.namesLocal P p ||
    Expr.namesLocal P d || Expr.namesLocal P eq
  | .unseq ⟨ops⟩ inner => AtomicLowering.namesLocalOps P ops || AtomicLowering.namesLocal P inner
  | .withPre pre inner => Expr.namesLocal P pre || AtomicLowering.namesLocal P inner
def AtomicLowering.namesLocalOps (P : String → Bool) : List (Expr × Option LocalDecl) → Bool
  | [] => false
  | (e, t) :: ops => Expr.namesLocal P e || t.any (P ·.name) || AtomicLowering.namesLocalOps P ops
def AtomicOrder.namesLocal (P : String → Bool) : AtomicOrder → Bool
  | .const _ => false
  | .runtime e => Expr.namesLocal P e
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
def Init.namesLocal (P : String → Bool) : Init → Bool
  | .none | .empty .. | .string .. => false
  | .expr e _ | .scalar e _ _ _ => Expr.namesLocal P e
  | .rangeValue t e _ => P t.name || Expr.namesLocal P e
  | .steps ⟨ss⟩ => InitStep.namesLocalL P ss
  | .list ⟨items⟩ _ _ => InitItem.namesLocalL P items
  | .compound _ _ _ i => Init.namesLocal P i
/-- (The items lowering lowers: not those later ones override.) -/
def InitItem.namesLocalL (P : String → Bool) : List InitItem → Bool
  | [] => false
  | .mk _ _ x o _ _ :: is => (o == .live && Init.namesLocal P x) || InitItem.namesLocalL P is
def Stmt.namesLocal (P : String → Bool) : Stmt → Bool
  | .expr e => Expr.namesLocal P e
  | .init _ ⟨steps⟩ => InitStep.namesLocalL P steps
  | .initObject _ _ init => Init.namesLocal P init
  | .block _ ⟨body⟩ | .seq ⟨body⟩ => Stmt.namesLocalL P body
  | .ite c a (some b) => Expr.namesLocal P c || Stmt.namesLocal P a || Stmt.namesLocal P b
  | .ite c a none => Expr.namesLocal P c || Stmt.namesLocal P a
  | .while c s | .switch c s => Expr.namesLocal P c || Stmt.namesLocal P s
  | .doWhile s c => Stmt.namesLocal P s || Expr.namesLocal P c
  | .for c st s _ => Expr.namesLocalO P c || Expr.namesLocalO P st || Stmt.namesLocal P s
  | .case _ _ s | .default s | .label _ s => Stmt.namesLocal P s
  | .ret e => Expr.namesLocalO P e
  | .computedGoto e => Expr.namesLocal P e
  | .goto _ | .break | .continue | .null | .vmStatic .. | .typedef .. | .pragma _
  | .declare _ => false
  | .vlaBound _ e _ | .vlaAlloc _ e _ | .typeofOperand _ e => Expr.namesLocal P e
  | .vlaObject _ t _ _ _ => typeNamesBound P t.ty
  | .asm _ ⟨outs⟩ ⟨ins⟩ => Expr.namesLocalL P outs || Expr.namesLocalL P ins
def Stmt.namesLocalL (P : String → Bool) : List Stmt → Bool
  | [] => false
  | s :: ss => Stmt.namesLocal P s || Stmt.namesLocalL P ss
end

/-- Whether a function called by an atomic operation is the global `s`
with `P s`. -/
def LibFn.namesGlobal (P : String → Bool) (f : LibFn) : Bool :=
  match f.fn with
  | .global s _ => P s
  | _ => false

mutual
/-- Whether an expression names an object or function of static storage
(`var (global n)`) with `P n` anywhere in it (statement expressions and
compound literals included). -/
def Expr.namesGlobal (P : String → Bool) : Expr → Bool
  | .mk n _ _ _ _ => ExprNode.namesGlobal P n
def ExprNode.namesGlobal (P : String → Bool) : ExprNode → Bool
  | .paren e _ | .sizeofExpr _ e | .offsetof _ _ _ e | .typesCompatible _ _ _ _ e | .generic _ e _ _ _
  | .alignofExpr _ e | .unevaluatedBounds _ e | .folded _ e | .foldedArgs _ e | .extension e | .plus e
  | .calleeWrappers _ e | .staticCompoundLit e | .realImag _ e =>
    Expr.namesGlobal P e
  -- (The object, the operand and the operation.)
  | .atomicCompound _ l r a => Expr.namesGlobal P l || Expr.namesGlobalO P r || AtomicLowering.namesGlobal P a
  | .atomicOp a => AtomicLowering.namesGlobal P a
  -- (The evaluated arguments, and the rest of the value.)
  | .builtinCall _ ⟨args⟩ _ (.atomic a) => Expr.namesGlobalL P args || AtomicLowering.namesGlobal P a
  -- (The library function called.)
  | .builtinCall _ ⟨args⟩ _ (.libCall (.global s _) _ _) => P s || Expr.namesGlobalL P args
  | .builtinCall _ ⟨args⟩ _ _ => Expr.namesGlobalL P args
  | .vlaSizeofExpr x sz ev => (ev && Expr.namesGlobal P x) || Expr.namesGlobal P sz
  | .var (.global n _) => P n
  | .var _ | .intConst _ | .enumConst .. | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .labelAddr .. => false
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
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
  | .call f ⟨args⟩ _ _ => Expr.namesGlobal P f || Expr.namesGlobalL P args
  | .builtin _ ⟨args⟩ _ _ => Expr.namesGlobalL P args
  | .compoundLit _ init _ => Init.namesGlobal P init
  | .stmtExpr _ ⟨body⟩ v => Stmt.namesGlobalL P body || Expr.namesGlobalO P v
  | .stmtExprValue e _ ⟨after⟩ => Expr.namesGlobal P e || Stmt.namesGlobalL P after
  | .vaListCopy e _ => Expr.namesGlobal P e
  | .vmTypeName ⟨pre⟩ x => Stmt.namesGlobalL P pre || Expr.namesGlobal P x
/-- (`AtomicLowering`: its operands, and the functions it calls.) -/
def AtomicLowering.namesGlobal (P : String → Bool) : AtomicLowering → Bool
  | .native e => Expr.namesGlobal P e
  | .libCall f ⟨args⟩ => LibFn.namesGlobal P f || Expr.namesGlobalL P args
  | .load f p _ o t => LibFn.namesGlobal P f || false || Expr.namesGlobal P p || AtomicOrder.namesGlobal P o
  | .store f p v _ o t _ => LibFn.namesGlobal P f || false || Expr.namesGlobal P p || Expr.namesGlobal P v ||
    AtomicOrder.namesGlobal P o
  | .exchange f p v _ o t1 t2 => LibFn.namesGlobal P f || false || Expr.namesGlobal P p || Expr.namesGlobal P v ||
    AtomicOrder.namesGlobal P o
  | .compareExchange f p e d _ so fo t => LibFn.namesGlobal P f || false || Expr.namesGlobal P p || Expr.namesGlobal P e ||
    Expr.namesGlobal P d || AtomicOrder.namesGlobal P so || AtomicOrder.namesGlobal P fo
  | .rmwLoop l c _ obj v _ o _ _ ot pt vt t1 t2 => LibFn.namesGlobal P l || LibFn.namesGlobal P c || false || false ||
    Expr.namesGlobal P obj || Expr.namesGlobal P v || AtomicOrder.namesGlobal P o
  | .syncCas obj old new _ t lib => false || (lib.any fun (f, _, _) => LibFn.namesGlobal P f) ||
    Expr.namesGlobal P obj || Expr.namesGlobal P old || Expr.namesGlobal P new
  | .syncValLoop l c p d _ dt v eq => LibFn.namesGlobal P l || LibFn.namesGlobal P c || false || false || Expr.namesGlobal P p ||
    Expr.namesGlobal P d || Expr.namesGlobal P eq
  | .unseq ⟨ops⟩ inner => AtomicLowering.namesGlobalOps P ops || AtomicLowering.namesGlobal P inner
  | .withPre pre inner => Expr.namesGlobal P pre || AtomicLowering.namesGlobal P inner
def AtomicLowering.namesGlobalOps (P : String → Bool) : List (Expr × Option LocalDecl) → Bool
  | [] => false
  | (e, t) :: ops => Expr.namesGlobal P e || false || AtomicLowering.namesGlobalOps P ops
def AtomicOrder.namesGlobal (P : String → Bool) : AtomicOrder → Bool
  | .const _ => false
  | .runtime e => Expr.namesGlobal P e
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
def Init.namesGlobal (P : String → Bool) : Init → Bool
  | .none | .empty .. | .string .. => false
  | .expr e _ | .scalar e _ _ _ => Expr.namesGlobal P e
  | .rangeValue t e _ => Expr.namesGlobal P e
  | .steps ⟨ss⟩ => InitStep.namesGlobalL P ss
  | .list ⟨items⟩ _ _ => InitItem.namesGlobalL P items
  | .compound _ _ _ i => Init.namesGlobal P i
/-- (The items lowering lowers: not those later ones override.) -/
def InitItem.namesGlobalL (P : String → Bool) : List InitItem → Bool
  | [] => false
  | .mk _ _ x o _ _ :: is => (o == .live && Init.namesGlobal P x) || InitItem.namesGlobalL P is
def Stmt.namesGlobal (P : String → Bool) : Stmt → Bool
  | .expr e => Expr.namesGlobal P e
  | .init _ ⟨steps⟩ => InitStep.namesGlobalL P steps
  | .initObject _ _ init => Init.namesGlobal P init
  | .block _ ⟨body⟩ | .seq ⟨body⟩ => Stmt.namesGlobalL P body
  | .ite c a (some b) => Expr.namesGlobal P c || Stmt.namesGlobal P a || Stmt.namesGlobal P b
  | .ite c a none => Expr.namesGlobal P c || Stmt.namesGlobal P a
  | .while c s | .switch c s => Expr.namesGlobal P c || Stmt.namesGlobal P s
  | .doWhile s c => Stmt.namesGlobal P s || Expr.namesGlobal P c
  | .for c st s _ => Expr.namesGlobalO P c || Expr.namesGlobalO P st || Stmt.namesGlobal P s
  | .case _ _ s | .default s | .label _ s => Stmt.namesGlobal P s
  | .ret e => Expr.namesGlobalO P e
  | .computedGoto e => Expr.namesGlobal P e
  | .goto _ | .break | .continue | .null | .vmStatic .. | .typedef .. | .pragma _ => false
  | .vlaBound _ e _ | .vlaAlloc _ e _ | .typeofOperand _ e => Expr.namesGlobal P e
  | .vlaObject .. | .declare _ => false
  | .asm _ ⟨outs⟩ ⟨ins⟩ => Expr.namesGlobalL P outs || Expr.namesGlobalL P ins
def Stmt.namesGlobalL (P : String → Bool) : List Stmt → Bool
  | [] => false
  | s :: ss => Stmt.namesGlobal P s || Stmt.namesGlobalL P ss
end

/-! ## Traversal -/

mutual
/-- Fold `f` over every expression and `g` over every statement in `e` that
lowering keeps, outermost first: the evaluation traversal, for analyses
of what the program evaluates or refers to (`Elab.referencedKeys`). It
looks through parentheses (`f` sees a `paren` node but not the expression
in it), visits the value of a `sizeof` but not its unevaluated operand,
and the operand of a variable length array's `sizeof` only when it is
evaluated. `foldSrcE` is the source traversal. -/
@[specialize] partial def foldE {σ : Type} (f : σ → Expr → σ) (g : σ → Stmt → σ) (acc : σ) (e : Expr) : σ :=
  let acc := f acc e
  let r := foldE f g
  match e.node with
  | .paren x _ | .sizeofExpr _ x | .offsetof _ _ _ x | .typesCompatible _ _ _ _ x | .generic _ x _ _ _
  | .alignofExpr _ x | .unevaluatedBounds _ x | .folded _ x | .foldedArgs _ x | .extension x | .plus x
  | .calleeWrappers _ x | .staticCompoundLit x | .realImag _ x =>
    r acc x
  -- (An atomic operation lowering expands: its operands, and a reference
  -- to each function it calls, as the expansion's calls have.)
  | .builtinCall _ _ _ (.atomic a) | .atomicCompound _ _ _ a | .atomicOp a =>
    a.libFns.foldl (fun acc fn => f acc (.mk (.var fn.fn) (.ofType (.function fn.declared)) .lvalue e.loc {}))
      (a.operands.foldl r acc)
  | .builtinCall _ as _ _ => as.foldl r acc
  | .vlaSizeofExpr x sz ev => r (if ev then r acc x else acc) sz
  | .var _ | .intConst _ | .enumConst .. | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .labelAddr .. => acc
  | .vlaSizeof _ x | .conv _ x _ _ _ | .unary _ _ x | .logNot x | .deref x _ | .addrOf x | .member x _ _
  | .bitField x _ _ | .complexPart _ x | .vaArg x | .incDec _ _ x _ _ _ | .ptrIncDec _ _ x _ => r acc x
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _ | .intPtrAddAssign a b _ _
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
    r (r acc a) b
  | .cond x a b | .vmPtrAdd x a b _ | .vmPtrDiff x a b | .vmPtrCompoundAssign x a b _ => r (r (r acc x) a) b
  | .call fn args _ _ => args.foldl r (r acc fn)
  | .builtin _ args _ _ => args.foldl r acc
  | .compoundLit _ init _ => foldInit f g acc init
  | .vmTypeName pre x => r (pre.foldl (foldS f g) acc) x
  | .stmtExpr _ body v =>
    let acc := body.foldl (foldS f g) acc
    match v with
    | some v => r acc v
    | none => acc
  -- (The value, and the read of the temporary that lowering makes.)
  | .stmtExprValue x d after =>
    r (after.foldl (foldS f g) (r acc x)) (.mk (.conv .lvalue (.mk (.var (.local d.name)) d.var.type .lvalue e.loc {}) false false [])
      e.ty .rvalue e.loc {})
  | .vaListCopy x _ => r acc x
  | .atomicFence _ | .atomicSignalFence _ => acc
  | .atomicLoad x _ _ => r acc x
  | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _ => r (r acc a) b
  | .atomicCompareExchange a b d .. => r (r (r acc a) b) d

@[specialize] partial def foldI {σ : Type} (f : σ → Expr → σ) (g : σ → Stmt → σ) (acc : σ) : InitStep → σ
  | .store _ v => foldE f g acc v
  | _ => acc

/-- The values of an initialiser that lowering lowers, each once (a
range's for all of its elements): not those of the items later ones
override, nor its designators. -/
@[specialize] partial def foldInit {σ : Type} (f : σ → Expr → σ) (g : σ → Stmt → σ) (acc : σ) : Init → σ
  | .expr e _ | .scalar e _ _ _ | .rangeValue _ e _ => foldE f g acc e
  | .steps ss => ss.foldl (fun acc st => match st with | .store _ v => foldE f g acc v | _ => acc) acc
  | .list items _ _ => items.foldl (fun acc it => if it.leftOut then acc else foldInit f g acc it.init) acc
  | .compound _ _ _ i => foldInit f g acc i
  | .none | .empty .. | .string .. => acc

@[specialize] partial def foldS {σ : Type} (f : σ → Expr → σ) (g : σ → Stmt → σ) (acc : σ) (s : Stmt) : σ :=
  let acc := g acc s
  let e := foldE f g
  let st := foldS f g
  match s with
  | .expr x => e acc x
  | .init _ steps => steps.foldl (foldI f g) acc
  | .initObject _ _ init => foldInit f g acc init
  | .block _ body | .seq body => body.foldl st acc
  | .ite c t el => let acc := st (e acc c) t; match el with | some el => st acc el | none => acc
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
  | .case _ _ b | .default b | .label _ b => st acc b
  | .ret (some x) | .vlaBound _ x _ | .vlaAlloc _ x _ | .typeofOperand _ x | .computedGoto x => e acc x
  | .asm _ outs ins => ins.foldl e (outs.foldl e acc)
  | _ => acc
end

mutual
/-- Fold `f` over every expression and `g` over every statement in `e` as
written, outermost first: the source traversal, for readers of the
source (spans, typedef names). Each `paren` node (a run of parentheses) and the expression in it
are visited, and the operand of `sizeof` (`sizeofExpr`, `vlaSizeofExpr`)
and of `__alignof__` (`alignofExpr`), but not the value or size that
typing computed for it; and a type name's bounds that are not evaluated
(`unevaluatedBounds`), which `Expr.rawNode` looks through, so the node
itself is matched (`Expr.ownNode`); and the string literal of a string
initialiser (`Init.string`); and an expression as written that typing
folded (`folded`: `written`, not the value), and the arguments of a
builtin call that typing folded into it (`foldedArgs`, after the call).
With `kept :=
false`, the elaborator's traversal, those (what typing keeps only for the
readers of the tree, #503, #508) are not visited, and a folded
expression's value is, in place of its written form: the elaborator's
queries (`hasConstantP`, `rvalueMayAlias`, `refuseUnsetBound`) see what
they saw before the tree kept them. `foldE` is the evaluation traversal. -/
partial def foldSrcE {σ : Type} (f : σ → Expr → σ) (g : σ → Stmt → σ) (acc : σ) (e : Expr)
    (kept : Bool := true) : σ :=
  let acc := f acc e
  let r := fun acc x => foldSrcE f g acc x kept
  match e.ownNode with
  | .paren x _ | .sizeofExpr x _ | .vlaSizeofExpr x _ _ => r acc x
  | .alignofExpr x _ => if kept then r acc x else acc
  | .offsetof _ _ xs _ => xs.foldl r acc
  | .typesCompatible _ _ ab bb _ => bb.foldl (fun acc (_, x) => r acc x) (ab.foldl (fun acc (_, x) => r acc x) acc)
  -- (The bounds as written, then the expression they are written in: the
  -- `sizeof` or `_Alignof`, a leaf, or the cast, whose operand follows
  -- its type name.)
  | .unevaluatedBounds bs x => r (if kept then bs.foldl (fun acc (_, y) => r acc y) acc else acc) x
  -- (The expression as written, not the value typing folded it to; for
  -- the elaborator, the value, as before the tree kept it, #508.)
  | .folded w v => if kept then r acc w else r acc v
  -- (The call as typing made it, then the arguments it folded, in
  -- source order, which follow its operands as written in the cases
  -- typing folds (the orders, the `weak` flag, the type of
  -- `__builtin_object_size`), but for the size of a lock-free query that
  -- is a library call, `__atomic_is_lock_free (2 + 2, p)`, which comes
  -- after `p`, and the constant made for it (with the call's span). The
  -- node is the call's, not the arguments' places in it: a reader that
  -- needs the source order sorts by span.)
  | .foldedArgs as x => let acc := r acc x; if kept then as.foldl r acc else acc
  | .extension x | .plus x | .calleeWrappers _ x | .staticCompoundLit x | .realImag _ x => r acc x
  | .generic c x _ os i => (os.extract i os.size).foldl r (r ((os.extract 0 i).foldl r (r acc c)) x)
  -- An atomic builtin has its operands in the operation typing resolved
  -- alone (its `args` are empty, `Elab.atomicCallE`), as an `atomicOp`
  -- does; an atomic compound assignment is visited as written, `lhs` and
  -- `rhs`, which its `AtomicLowering` holds again (that is `foldE`'s).
  | .builtinCall _ args un (.atomic a) => a.operands.foldl r (un.foldl r (args.foldl r acc))
  | .builtinCall _ args un _ => un.foldl r (args.foldl r acc)
  | .atomicCompound _ l rhs _ =>
    match rhs with
    | some x => r (r acc l) x
    | none => r acc l
  | .atomicOp a => a.operands.foldl r acc
  | .var _ | .intConst _ | .enumConst .. | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .labelAddr .. => acc
  | .vlaSizeof _ x | .conv _ x _ _ _ | .unary _ _ x | .logNot x | .deref x _ | .addrOf x | .member x _ _
  | .bitField x _ _ | .complexPart _ x | .vaArg x | .incDec _ _ x _ _ _ | .ptrIncDec _ _ x _ => r acc x
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _ | .intPtrAddAssign a b _ _
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
    r (r acc a) b
  | .cond x a b | .vmPtrAdd x a b _ | .vmPtrDiff x a b | .vmPtrCompoundAssign x a b _ => r (r (r acc x) a) b
  | .call fn args _ _ => args.foldl r (r acc fn)
  | .builtin _ args _ _ => args.foldl r acc
  | .compoundLit _ init _ => foldSrcInit f g acc init kept
  | .vmTypeName pre x => r (pre.foldl (foldSrcS f g · · kept) acc) x
  | .stmtExpr _ body v =>
    let acc := body.foldl (foldSrcS f g · · kept) acc
    match v with
    | some v => r acc v
    | none => acc
  | .stmtExprValue x _ after => after.foldl (foldSrcS f g · · kept) (r acc x)
  | .vaListCopy x _ => r acc x
  | .atomicFence _ | .atomicSignalFence _ => acc
  | .atomicLoad x _ _ => r acc x
  | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _ => r (r acc a) b
  | .atomicCompareExchange a b d .. => r (r (r acc a) b) d

partial def foldSrcI {σ : Type} (f : σ → Expr → σ) (g : σ → Stmt → σ) (acc : σ) (i : InitStep)
    (kept : Bool := true) : σ :=
  match i with
  | .store _ v => foldSrcE f g acc v kept
  | _ => acc

/-- (Every item, those later ones override included, and its designators'
expressions, before its initialiser.) -/
partial def foldSrcInit {σ : Type} (f : σ → Expr → σ) (g : σ → Stmt → σ) (acc : σ) (i : Init)
    (kept : Bool := true) : σ :=
  match i with
  | .expr e _ | .scalar e _ _ _ | .rangeValue _ e _ => foldSrcE f g acc e kept
  | .steps ss => ss.foldl (foldSrcI f g · · kept) acc
  | .compound _ _ _ i => foldSrcInit f g acc i kept
  | .list items _ _ => items.foldl (init := acc) fun acc it =>
    let acc := it.designators.foldl (init := acc) fun acc d => match d with
      | .member .. => acc
      | .index e _ _ => foldSrcE f g acc e kept
      | .range lo hi _ _ _ => foldSrcE f g (foldSrcE f g acc lo kept) hi kept
    foldSrcInit f g acc it.init kept
  -- (The literal as written, kept for the readers of the source, #503.)
  | .string e _ _ => if kept then foldSrcE f g acc e kept else acc
  | .none | .empty .. => acc

partial def foldSrcS {σ : Type} (f : σ → Expr → σ) (g : σ → Stmt → σ) (acc : σ) (s : Stmt)
    (kept : Bool := true) : σ :=
  let acc := g acc s
  let e := fun acc x => foldSrcE f g acc x kept
  let st := fun acc x => foldSrcS f g acc x kept
  match s with
  | .expr x => e acc x
  | .init _ steps => steps.foldl (foldSrcI f g · · kept) acc
  | .initObject _ _ init => foldSrcInit f g acc init kept
  | .block _ body | .seq body => body.foldl st acc
  | .ite c t el => let acc := st (e acc c) t; match el with | some el => st acc el | none => acc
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
  | .case _ _ b | .default b | .label _ b => st acc b
  | .ret (some x) | .vlaBound _ x _ | .vlaAlloc _ x _ | .typeofOperand x _ | .computedGoto x => e acc x
  | .asm _ outs ins => ins.foldl e (outs.foldl e acc)
  | _ => acc
end



/-- Whether every expression directly in `n` has a span, so that
`fillN` would give `n` itself (a statement expression or a compound
literal: never, `fillN` fills their statements and steps). -/
def ExprNode.operandsSpanned : ExprNode → Bool
  | .generic c x _ os _ => c.span != {} && x.span != {} && os.all (·.span != {})
  | .builtinCall _ args un l => (match l with
      | .atomic a => a.operands.all (·.span != {})
      | _ => true) &&
    args.all (·.span != {}) && un.all (·.span != {})
  | .atomicOp a => a.operands.all (·.span != {})
  | .offsetof _ _ xs v => v.span != {} && xs.all (·.span != {})
  | .typesCompatible _ _ ab bb v => v.span != {} && ab.all (·.2.span != {}) && bb.all (·.2.span != {})
  | .unevaluatedBounds bs e => e.span != {} && bs.all (·.2.span != {})
  | .alignofExpr a b | .folded a b => a.span != {} && b.span != {}
  | .foldedArgs as x => x.span != {} && as.all (·.span != {})
  | .extension x | .plus x | .calleeWrappers _ x | .staticCompoundLit x | .realImag _ x => x.span != {}
  | .atomicCompound _ l rhs a => a.operands.all (·.span != {}) && l.span != {} && rhs.all (·.span != {})
  | .paren e _ | .conv _ e _ _ _ | .vlaSizeof _ e | .unary _ _ e | .logNot e | .deref e _ | .addrOf e
  | .member e _ _ | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _
  | .vaArg e | .atomicLoad e _ _ => e.span != {}
  | .sizeofExpr a b | .vlaSizeofExpr a b _ | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _
  | .ptrDiff a b _ | .logAnd a b | .logOr a b | .comma a b | .assign a b
  | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _ | .intPtrAddAssign a b _ _
  | .vmPtrIncDec _ _ a b | .vlaBoundExpr _ a b | .atomicStore a b _ _ | .atomicExchange a b _ _
  | .atomicRMW _ a b _ _ => a.span != {} && b.span != {}
  | .vmPtrAdd a b c _ | .vmPtrDiff a b c | .cond a b c | .vmPtrCompoundAssign a b c _
  | .atomicCompareExchange a b c .. => a.span != {} && b.span != {} && c.span != {}
  | .call fn args _ _ => fn.span != {} && args.all (·.span != {})
  | .builtin _ args _ _ => args.all (·.span != {})
  | .var _ | .stringLit _ | .intConst _ | .enumConst .. | .floatConst _ | .complexConst .. | .sizeofType ..
  | .alignofType .. | .labelAddr .. | .atomicFence _ | .atomicSignalFence _ => true
  | .stmtExprValue e _ after => e.span != {} && after.isEmpty
  | .vaListCopy e _ => e.span != {}
  | .compoundLit .. | .stmtExpr .. | .vmTypeName .. => false

mutual
/-- `e` with the span `sp` if it has none (it was made by the elaborator,
not written: an implicit conversion, an expansion's temporary), and so
the expressions in it, through its statements: every expression has the
span of the source expression it comes from (`elabRaw`). An expression
written in the source has its own span already, and so do those in it. -/
partial def fillE (sp : Span) (e : Expr) : Expr :=
  if e.span != {} then e else
  match e with
  | .mk n t c l _ => .mk (fillN sp n) t c l sp

partial def fillN (sp : Span) : ExprNode → ExprNode
  | .paren e ls => .paren (fillE sp e) ls
  | .sizeofExpr o v => .sizeofExpr (fillE sp o) (fillE sp v)
  | .offsetof t ds xs v => .offsetof t ds (xs.map (fillE sp)) (fillE sp v)
  | .typesCompatible a b ab bb v =>
    .typesCompatible a b (ab.map fun (n, x) => (n, fillE sp x)) (bb.map fun (n, x) => (n, fillE sp x)) (fillE sp v)
  | .alignofExpr o v => .alignofExpr (fillE sp o) (fillE sp v)
  | .unevaluatedBounds bs x => .unevaluatedBounds (bs.map fun (n, y) => (n, fillE sp y)) (fillE sp x)
  | .folded w v => .folded (fillE sp w) (fillE sp v)
  | .foldedArgs as x => .foldedArgs (as.map (fillE sp)) (fillE sp x)
  | .extension x => .extension (fillE sp x)
  | .plus x => .plus (fillE sp x)
  | .calleeWrappers ws x => .calleeWrappers ws (fillE sp x)
  | .staticCompoundLit x => .staticCompoundLit (fillE sp x)
  | .realImag i x => .realImag i (fillE sp x)
  | .generic c x ts os i => .generic (fillE sp c) (fillE sp x) ts (os.map (fillE sp)) i
  | .builtinCall n as un l => .builtinCall n (as.map (fillE sp)) (un.map (fillE sp))
    (match l with
      | .atomic a => .atomic (a.map (fillE sp))
      | l => l)
  | .atomicCompound o l r a => .atomicCompound o (fillE sp l) (r.map (fillE sp)) (a.map (fillE sp))
  | .atomicOp a => .atomicOp (a.map (fillE sp))
  | .vlaSizeofExpr o sz ev => .vlaSizeofExpr (fillE sp o) (fillE sp sz) ev
  | n@(.var _) | n@(.stringLit _) | n@(.intConst _) | n@(.enumConst ..) | n@(.floatConst _) | n@(.complexConst ..)
  | n@(.sizeofType ..) | n@(.alignofType ..) | n@(.labelAddr ..) => n
  | .conv k e c fa rp => .conv k (fillE sp e) c fa rp
  | .vlaSizeof t e => .vlaSizeof t (fillE sp e)
  | .unary op k e => .unary op k (fillE sp e)
  | .logNot e => .logNot (fillE sp e)
  | .arith op k a b fa => .arith op k (fillE sp a) (fillE sp b) fa
  | .cmp op k a b fa => .cmp op k (fillE sp a) (fillE sp b) fa
  | .ptrAdd p i sz sub => .ptrAdd (fillE sp p) (fillE sp i) sz sub
  | .ptrDiff a b sz => .ptrDiff (fillE sp a) (fillE sp b) sz
  | .vmPtrAdd p i sz sub => .vmPtrAdd (fillE sp p) (fillE sp i) (fillE sp sz) sub
  | .vmPtrDiff a b sz => .vmPtrDiff (fillE sp a) (fillE sp b) (fillE sp sz)
  | .logAnd a b => .logAnd (fillE sp a) (fillE sp b)
  | .logOr a b => .logOr (fillE sp a) (fillE sp b)
  | .cond c a b => .cond (fillE sp c) (fillE sp a) (fillE sp b)
  | .comma a b => .comma (fillE sp a) (fillE sp b)
  | .deref e sb => .deref (fillE sp e) sb
  | .addrOf e => .addrOf (fillE sp e)
  | .member e c i => .member (fillE sp e) c i
  | .bitField e c i => .bitField (fillE sp e) c i
  | .complexPart im e => .complexPart im (fillE sp e)
  | .assign a b => .assign (fillE sp a) (fillE sp b)
  | .compoundAssign op k a b ct ck bk fa => .compoundAssign op k (fillE sp a) (fillE sp b) ct ck bk fa
  | .ptrCompoundAssign a i sz sub => .ptrCompoundAssign (fillE sp a) (fillE sp i) sz sub
  | .intPtrAddAssign a p sz fc => .intPtrAddAssign (fillE sp a) (fillE sp p) sz fc
  | .incDec pre inc e k ct fa => .incDec pre inc (fillE sp e) k ct fa
  | .ptrIncDec pre inc e sz => .ptrIncDec pre inc (fillE sp e) sz
  | .vmPtrCompoundAssign a i sz sub => .vmPtrCompoundAssign (fillE sp a) (fillE sp i) (fillE sp sz) sub
  | .vmPtrIncDec pre inc e sz => .vmPtrIncDec pre inc (fillE sp e) (fillE sp sz)
  | .vlaBoundExpr b x r => .vlaBoundExpr b (fillE sp x) (fillE sp r)
  | .call fn args ft g => .call (fillE sp fn) (args.map (fillE sp)) ft g
  | .builtin b args n fa => .builtin b (args.map (fillE sp)) n fa
  | .vaArg e => .vaArg (fillE sp e)
  | .compoundLit n init d => .compoundLit n (fillInit sp init) d
  | .stmtExpr sc body v => .stmtExpr sc (body.map (fillS sp)) (v.map (fillE sp))
  | .stmtExprValue e d after => .stmtExprValue (fillE sp e) d (after.map (fillS sp))
  | .vaListCopy e d => .vaListCopy (fillE sp e) d
  | .vmTypeName pre x => .vmTypeName (pre.map (fillS sp)) (fillE sp x)
  | .atomicLoad o m bf => .atomicLoad (fillE sp o) m bf
  | .atomicStore o v m bf => .atomicStore (fillE sp o) (fillE sp v) m bf
  | .atomicExchange o v m bf => .atomicExchange (fillE sp o) (fillE sp v) m bf
  | .atomicRMW op o v old m => .atomicRMW op (fillE sp o) (fillE sp v) old m
  | .atomicCompareExchange o e d w s fl bf wb =>
    .atomicCompareExchange (fillE sp o) (fillE sp e) (fillE sp d) w s fl bf wb
  | n@(.atomicFence _) | n@(.atomicSignalFence _) => n

partial def fillI (sp : Span) : InitStep → InitStep
  | .store p v => .store p (fillE sp v)
  | s => s

partial def fillInit (sp : Span) (i : Init) : Init := i.map (fillE sp) (fillI sp)

partial def fillS (sp : Span) : Stmt → Stmt
  | .expr e => .expr (fillE sp e)
  | .init n steps => .init n (steps.map (fillI sp))
  | .initObject n t init => .initObject n t (fillInit sp init)
  | .block sc body => .block sc (body.map (fillS sp))
  | .seq body => .seq (body.map (fillS sp))
  | .ite c t e => .ite (fillE sp c) (fillS sp t) (e.map (fillS sp))
  | .while c b => .while (fillE sp c) (fillS sp b)
  | .doWhile b c => .doWhile (fillS sp b) (fillE sp c)
  | .for c s b i => .for (c.map (fillE sp)) (s.map (fillE sp)) (fillS sp b) i
  | .switch e b => .switch (fillE sp e) (fillS sp b)
  | .case lo hi s => .case lo hi (fillS sp s)
  | .default s => .default (fillS sp s)
  | .label n s => .label n (fillS sp s)
  | .ret e => .ret (e.map (fillE sp))
  | .computedGoto e => .computedGoto (fillE sp e)
  | .vlaBound b e d => .vlaBound b (fillE sp e) d
  | .typeofOperand o v => .typeofOperand (fillE sp o) (fillE sp v)
  | .vlaAlloc n e al => .vlaAlloc n (fillE sp e) al
  | .asm a outs ins => .asm a (outs.map (fillE sp)) (ins.map (fillE sp))
  | s => s
end

mutual
/-- `e` with each `folded` node in it replaced by its `value` (through
its statements and initialisers): the value of a `folded` node of a
statement expression (`({ (0, x); })`, #508), which its `written` holds
too, holds what is folded in it once, in `written`, so that nested ones
do not double at each level. It lowers as `e` does. -/
partial def unfoldE (e : Expr) : Expr :=
  match e with
  | .mk (.folded _ v) .. => unfoldE v
  | .mk n t c l sp => .mk (unfoldN n) t c l sp

partial def unfoldN : ExprNode → ExprNode
  | .paren e ls => .paren (unfoldE e) ls
  | .sizeofExpr o v => .sizeofExpr (unfoldE o) (unfoldE v)
  | .offsetof t ds xs v => .offsetof t ds (xs.map unfoldE) (unfoldE v)
  | .typesCompatible a b ab bb v =>
    .typesCompatible a b (ab.map fun (n, x) => (n, unfoldE x)) (bb.map fun (n, x) => (n, unfoldE x)) (unfoldE v)
  | .alignofExpr o v => .alignofExpr (unfoldE o) (unfoldE v)
  | .unevaluatedBounds bs x => .unevaluatedBounds (bs.map fun (n, y) => (n, unfoldE y)) (unfoldE x)
  | .folded w v => .folded w (unfoldE v)
  | .foldedArgs as x => .foldedArgs (as.map unfoldE) (unfoldE x)
  | .extension x => .extension (unfoldE x)
  | .plus x => .plus (unfoldE x)
  | .calleeWrappers ws x => .calleeWrappers ws (unfoldE x)
  | .staticCompoundLit x => .staticCompoundLit (unfoldE x)
  | .realImag i x => .realImag i (unfoldE x)
  | .generic c x ts os i => .generic (unfoldE c) (unfoldE x) ts (os.map unfoldE) i
  | .builtinCall n as un l => .builtinCall n (as.map unfoldE) (un.map unfoldE)
    (match l with
      | .atomic a => .atomic (a.map unfoldE)
      | l => l)
  | .atomicCompound o l r a => .atomicCompound o (unfoldE l) (r.map unfoldE) (a.map unfoldE)
  | .atomicOp a => .atomicOp (a.map unfoldE)
  | .vlaSizeofExpr o sz ev => .vlaSizeofExpr (unfoldE o) (unfoldE sz) ev
  | n@(.var _) | n@(.stringLit _) | n@(.intConst _) | n@(.enumConst ..) | n@(.floatConst _) | n@(.complexConst ..)
  | n@(.sizeofType ..) | n@(.alignofType ..) | n@(.labelAddr ..) => n
  | .conv k e c fa rp => .conv k (unfoldE e) c fa rp
  | .vlaSizeof t e => .vlaSizeof t (unfoldE e)
  | .unary op k e => .unary op k (unfoldE e)
  | .logNot e => .logNot (unfoldE e)
  | .arith op k a b fa => .arith op k (unfoldE a) (unfoldE b) fa
  | .cmp op k a b fa => .cmp op k (unfoldE a) (unfoldE b) fa
  | .ptrAdd p i sz sub => .ptrAdd (unfoldE p) (unfoldE i) sz sub
  | .ptrDiff a b sz => .ptrDiff (unfoldE a) (unfoldE b) sz
  | .vmPtrAdd p i sz sub => .vmPtrAdd (unfoldE p) (unfoldE i) (unfoldE sz) sub
  | .vmPtrDiff a b sz => .vmPtrDiff (unfoldE a) (unfoldE b) (unfoldE sz)
  | .logAnd a b => .logAnd (unfoldE a) (unfoldE b)
  | .logOr a b => .logOr (unfoldE a) (unfoldE b)
  | .cond c a b => .cond (unfoldE c) (unfoldE a) (unfoldE b)
  | .comma a b => .comma (unfoldE a) (unfoldE b)
  | .deref e sb => .deref (unfoldE e) sb
  | .addrOf e => .addrOf (unfoldE e)
  | .member e c i => .member (unfoldE e) c i
  | .bitField e c i => .bitField (unfoldE e) c i
  | .complexPart im e => .complexPart im (unfoldE e)
  | .assign a b => .assign (unfoldE a) (unfoldE b)
  | .compoundAssign op k a b ct ck bk fa => .compoundAssign op k (unfoldE a) (unfoldE b) ct ck bk fa
  | .ptrCompoundAssign a i sz sub => .ptrCompoundAssign (unfoldE a) (unfoldE i) sz sub
  | .intPtrAddAssign a p sz fc => .intPtrAddAssign (unfoldE a) (unfoldE p) sz fc
  | .incDec pre inc e k ct fa => .incDec pre inc (unfoldE e) k ct fa
  | .ptrIncDec pre inc e sz => .ptrIncDec pre inc (unfoldE e) sz
  | .vmPtrCompoundAssign a i sz sub => .vmPtrCompoundAssign (unfoldE a) (unfoldE i) (unfoldE sz) sub
  | .vmPtrIncDec pre inc e sz => .vmPtrIncDec pre inc (unfoldE e) (unfoldE sz)
  | .vlaBoundExpr b x r => .vlaBoundExpr b (unfoldE x) (unfoldE r)
  | .call fn args ft g => .call (unfoldE fn) (args.map unfoldE) ft g
  | .builtin b args n fa => .builtin b (args.map unfoldE) n fa
  | .vaArg e => .vaArg (unfoldE e)
  | .compoundLit n init d => .compoundLit n (unfoldInit init) d
  | .stmtExpr sc body v => .stmtExpr sc (body.map unfoldS) (v.map unfoldE)
  | .stmtExprValue e d after => .stmtExprValue (unfoldE e) d (after.map unfoldS)
  | .vaListCopy e d => .vaListCopy (unfoldE e) d
  | .vmTypeName pre x => .vmTypeName (pre.map unfoldS) (unfoldE x)
  | .atomicLoad o m bf => .atomicLoad (unfoldE o) m bf
  | .atomicStore o v m bf => .atomicStore (unfoldE o) (unfoldE v) m bf
  | .atomicExchange o v m bf => .atomicExchange (unfoldE o) (unfoldE v) m bf
  | .atomicRMW op o v old m => .atomicRMW op (unfoldE o) (unfoldE v) old m
  | .atomicCompareExchange o e d w s fl bf wb =>
    .atomicCompareExchange (unfoldE o) (unfoldE e) (unfoldE d) w s fl bf wb
  | n@(.atomicFence _) | n@(.atomicSignalFence _) => n

partial def unfoldI : InitStep → InitStep
  | .store p v => .store p (unfoldE v)
  | s => s

partial def unfoldInit (i : Init) : Init := i.map unfoldE unfoldI

partial def unfoldS : Stmt → Stmt
  | .expr e => .expr (unfoldE e)
  | .init n steps => .init n (steps.map unfoldI)
  | .initObject n t init => .initObject n t (unfoldInit init)
  | .block sc body => .block sc (body.map unfoldS)
  | .seq body => .seq (body.map unfoldS)
  | .ite c t e => .ite (unfoldE c) (unfoldS t) (e.map unfoldS)
  | .while c b => .while (unfoldE c) (unfoldS b)
  | .doWhile b c => .doWhile (unfoldS b) (unfoldE c)
  | .for c s b i => .for (c.map unfoldE) (s.map unfoldE) (unfoldS b) i
  | .switch e b => .switch (unfoldE e) (unfoldS b)
  | .case lo hi s => .case lo hi (unfoldS s)
  | .default s => .default (unfoldS s)
  | .label n s => .label n (unfoldS s)
  | .ret e => .ret (e.map unfoldE)
  | .computedGoto e => .computedGoto (unfoldE e)
  | .vlaBound b e d => .vlaBound b (unfoldE e) d
  | .typeofOperand o v => .typeofOperand (unfoldE o) (unfoldE v)
  | .vlaAlloc n e al => .vlaAlloc n (unfoldE e) al
  | .asm a outs ins => .asm a (outs.map unfoldE) (ins.map unfoldE)
  | s => s
end

end LeanCFrontend.TypedSource
