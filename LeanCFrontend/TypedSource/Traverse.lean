/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.TypedSource.Same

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
  | .libCall _ ⟨args⟩ => false || Expr.namesLocalL P args
  | .load _ p _ o t => false || P t.name || Expr.namesLocal P p || AtomicOrder.namesLocal P o
  | .store _ p v _ o t _ => false || P t.name || Expr.namesLocal P p || Expr.namesLocal P v ||
    AtomicOrder.namesLocal P o
  | .exchange _ p v _ o t1 t2 => false || P t1.name || P t2.name || Expr.namesLocal P p || Expr.namesLocal P v ||
    AtomicOrder.namesLocal P o
  | .compareExchange _ p e d _ so fo t => false || P t.name || Expr.namesLocal P p || Expr.namesLocal P e ||
    Expr.namesLocal P d || AtomicOrder.namesLocal P so || AtomicOrder.namesLocal P fo
  | .rmwLoop _ _ _ obj v _ o _ _ ot pt vt t1 t2 => false || ot.any (P ·.name) || pt.any (P ·.name) || vt.any (P ·.name) || P t1.name ||
    P t2.name ||
    Expr.namesLocal P obj || Expr.namesLocal P v || AtomicOrder.namesLocal P o
  | .syncCas obj old new _ t lib => P t.name || (lib.any fun (_, _, t2) => P t2.name) ||
    Expr.namesLocal P obj || Expr.namesLocal P old || Expr.namesLocal P new
  | .syncValLoop _ _ p d _ dt v eq => false || dt.any (P ·.name) || P v.name || Expr.namesLocal P p ||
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

/-- `S e`, given a computation of it, `r`: `false` without computing it
where `e` is in memory one of the expressions `ks` known to have
`S k = false` (`withPtrEq`; the kernel and a proof see `r` computed). -/
def skipKnown {S : Expr → Bool} (e : Expr) :
    List {k : Expr // S k = false} → (Unit → {b : Bool // b = S e}) → {b : Bool // b = S e}
  | [], r => r ()
  | k :: ks, r =>
    ⟨!withPtrEq e k.1 (fun _ => !(skipKnown e ks r).1) (fun h => by
        rw [(skipKnown e ks r).2, h, k.2]; rfl),
      by simp [withPtrEq, (skipKnown e ks r).2]⟩


/-- Expressions known not to name what `Expr.namesLocal P` looks for: the
operands of an atomic compound assignment, which its lowering holds again
(#658). -/
abbrev KnownLocal (P : String → Bool) := List {k : Expr // Expr.namesLocal P k = false}

/-- The operands `l` and `r` of an atomic compound assignment, known not
to name. -/
def KnownLocal.ofCompound (P : String → Bool) (l : Expr) (r : Option Expr)
    (hl : Expr.namesLocal P l = false) (hr : Expr.namesLocalO P r = false) : KnownLocal P :=
  ⟨l, hl⟩ :: match r, hr with
    | some x, hr => [⟨x, by simpa [Expr.namesLocalO] using hr⟩]
    | none, _ => []

/-! `Expr.namesLocal` and the others, computed without walking twice the
operands of an atomic compound assignment, which its lowering holds again:
in the lowering, an expression that is one of them in memory (`skipKnown`)
is known not to name (#658). The definitions above, structural, are what a
proof unfolds and the kernel reduces; the compiled code runs these
instead (`@[csimp]`, proved equal). -/

mutual
def Expr.namesLocalF (P : String → Bool) (ks : KnownLocal P) :
    (x : Expr) → {b : Bool // b = Expr.namesLocal P x}
  | e@h:(.mk n _ _ _ _) =>
    let r := skipKnown e ks fun _ =>
      ⟨(ExprNode.namesLocalF P ks n).1, (ExprNode.namesLocalF P ks n).2.trans (by rw [h]; rfl)⟩
    ⟨r.1, r.2.trans (congrArg (Expr.namesLocal P) h)⟩
termination_by structural x => x
def ExprNode.namesLocalF (P : String → Bool) (ks : KnownLocal P) :
    (x : ExprNode) → {b : Bool // b = ExprNode.namesLocal P x}
  | .paren e _ | .sizeofExpr _ e | .offsetof _ _ _ e | .typesCompatible _ _ _ _ e | .generic _ e _ _ _ | .alignofExpr _ e | .unevaluatedBounds _ e | .folded _ e | .foldedArgs _ e | .extension e | .plus e | .calleeWrappers _ e | .staticCompoundLit e | .realImag _ e =>
    ⟨ (Expr.namesLocalF P ks e).1, by simp [ExprNode.namesLocal, (Expr.namesLocalF P ks e).2]⟩
  -- (The object, the operand and the operation.)
  | .atomicCompound _ l r a =>
    if h : ((Expr.namesLocalF P ks l).1 || (Expr.namesLocalOF P ks r).1) = true then
      ⟨true, by rw [(Expr.namesLocalF P ks l).2, (Expr.namesLocalOF P ks r).2] at h; simp [ExprNode.namesLocal, h]⟩
    else
      have h2 := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr h)
      have hl : Expr.namesLocal P l = false := by rw [← (Expr.namesLocalF P ks l).2]; exact h2.1
      have hr : Expr.namesLocalO P r = false := by rw [← (Expr.namesLocalOF P ks r).2]; exact h2.2
      have ra := AtomicLowering.namesLocalF P (KnownLocal.ofCompound P l r hl hr) a
      ⟨ra.1, by rw [ra.2]; simp [ExprNode.namesLocal, hl, hr]⟩
  | .atomicOp a =>
    ⟨(AtomicLowering.namesLocalF P ks a).1, by simp [ExprNode.namesLocal, (AtomicLowering.namesLocalF P ks a).2]⟩
  -- (The evaluated arguments, and the rest of the value.)
  | .builtinCall _ ⟨args⟩ _ v =>
    match v with
    | .atomic a => ⟨(Expr.namesLocalLF P ks args).1 || (AtomicLowering.namesLocalF P ks a).1, by simp [ExprNode.namesLocal, (Expr.namesLocalLF P ks args).2, (AtomicLowering.namesLocalF P ks a).2]⟩
    | .libCall _ _ _ => ⟨(Expr.namesLocalLF P ks args).1, by simp [ExprNode.namesLocal, (Expr.namesLocalLF P ks args).2]⟩
    | .arg _ | .sequencedArg _ _ | .intConst _ | .floatConst _ =>
      ⟨(Expr.namesLocalLF P ks args).1, by simp [ExprNode.namesLocal, (Expr.namesLocalLF P ks args).2]⟩
  | .vlaSizeofExpr x sz ev =>
    ⟨(ev && (Expr.namesLocalF P ks x).1) || (Expr.namesLocalF P ks sz).1, by simp [ExprNode.namesLocal, (Expr.namesLocalF P ks x).2, (Expr.namesLocalF P ks sz).2]⟩
  | .var (.local n) => ⟨P n, by simp [ExprNode.namesLocal]⟩
  | .var (.global _ _) => ⟨false, by simp [ExprNode.namesLocal]⟩
  | .intConst _ | .enumConst .. | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType .. | .alignofType .. | .labelAddr .. =>
    ⟨false, by simp [ExprNode.namesLocal]⟩
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _ | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e | .atomicLoad e _ _ =>
    ⟨ (Expr.namesLocalF P ks e).1, by simp [ExprNode.namesLocal, (Expr.namesLocalF P ks e).2]⟩
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _ | .intPtrAddAssign a b _ _ | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _ =>
    ⟨ (Expr.namesLocalF P ks a).1 || (Expr.namesLocalF P ks b).1, by simp [ExprNode.namesLocal, (Expr.namesLocalF P ks a).2, (Expr.namesLocalF P ks b).2]⟩
  | .cond a b c | .atomicCompareExchange a b c _ _ _ _ _ | .vmPtrAdd a b c _ | .vmPtrDiff a b c =>
    ⟨ (Expr.namesLocalF P ks a).1 || (Expr.namesLocalF P ks b).1 || (Expr.namesLocalF P ks c).1, by simp [ExprNode.namesLocal, (Expr.namesLocalF P ks a).2, (Expr.namesLocalF P ks b).2, (Expr.namesLocalF P ks c).2]⟩
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
    ⟨ (Expr.namesLocalF P ks a).1 || (Expr.namesLocalF P ks b).1, by simp [ExprNode.namesLocal, (Expr.namesLocalF P ks a).2, (Expr.namesLocalF P ks b).2]⟩
  | .vmPtrCompoundAssign a b c _ =>
    ⟨ (Expr.namesLocalF P ks a).1 || (Expr.namesLocalF P ks b).1 || (Expr.namesLocalF P ks c).1, by simp [ExprNode.namesLocal, (Expr.namesLocalF P ks a).2, (Expr.namesLocalF P ks b).2, (Expr.namesLocalF P ks c).2]⟩
  | .atomicFence _ | .atomicSignalFence _ =>
    ⟨false, by simp [ExprNode.namesLocal]⟩
  | .call f ⟨args⟩ _ _ =>
    ⟨(Expr.namesLocalF P ks f).1 || (Expr.namesLocalLF P ks args).1, by simp [ExprNode.namesLocal, (Expr.namesLocalF P ks f).2, (Expr.namesLocalLF P ks args).2]⟩
  | .builtin _ ⟨args⟩ _ _ =>
    ⟨(Expr.namesLocalLF P ks args).1, by simp [ExprNode.namesLocal, (Expr.namesLocalLF P ks args).2]⟩
  | .compoundLit _ init _ =>
    ⟨(Init.namesLocalF P ks init).1, by simp [ExprNode.namesLocal, (Init.namesLocalF P ks init).2]⟩
  | .stmtExpr _ ⟨body⟩ v =>
    ⟨(Stmt.namesLocalLF P ks body).1 || (Expr.namesLocalOF P ks v).1, by simp [ExprNode.namesLocal, (Stmt.namesLocalLF P ks body).2, (Expr.namesLocalOF P ks v).2]⟩
  -- (The value, and the temporary lowering reads it from.)
  | .stmtExprValue e d ⟨after⟩ =>
    ⟨(Expr.namesLocalF P ks e).1 || P d.name || (Stmt.namesLocalLF P ks after).1, by simp [ExprNode.namesLocal, (Expr.namesLocalF P ks e).2, (Stmt.namesLocalLF P ks after).2]⟩
  | .vaListCopy e _ =>
    ⟨(Expr.namesLocalF P ks e).1, by simp [ExprNode.namesLocal, (Expr.namesLocalF P ks e).2]⟩
  | .vmTypeName ⟨pre⟩ x =>
    ⟨(Stmt.namesLocalLF P ks pre).1 || (Expr.namesLocalF P ks x).1, by simp [ExprNode.namesLocal, (Stmt.namesLocalLF P ks pre).2, (Expr.namesLocalF P ks x).2]⟩
termination_by structural x => x
def AtomicLowering.namesLocalF (P : String → Bool) (ks : KnownLocal P) :
    (x : AtomicLowering) → {b : Bool // b = AtomicLowering.namesLocal P x}
  | .native e =>
    ⟨(Expr.namesLocalF P ks e).1, by simp [AtomicLowering.namesLocal, (Expr.namesLocalF P ks e).2]⟩
  | .libCall f ⟨args⟩ =>
    ⟨false || (Expr.namesLocalLF P ks args).1, by simp [AtomicLowering.namesLocal, (Expr.namesLocalLF P ks args).2]⟩
  | .load f p _ o t =>
    ⟨false || P t.name || (Expr.namesLocalF P ks p).1 || (AtomicOrder.namesLocalF P ks o).1, by simp [AtomicLowering.namesLocal, (Expr.namesLocalF P ks p).2, (AtomicOrder.namesLocalF P ks o).2]⟩
  | .store f p v _ o t _ =>
    ⟨false || P t.name || (Expr.namesLocalF P ks p).1 || (Expr.namesLocalF P ks v).1 || (AtomicOrder.namesLocalF P ks o).1, by simp [AtomicLowering.namesLocal, (Expr.namesLocalF P ks p).2, (Expr.namesLocalF P ks v).2, (AtomicOrder.namesLocalF P ks o).2]⟩
  | .exchange f p v _ o t1 t2 =>
    ⟨false || P t1.name || P t2.name || (Expr.namesLocalF P ks p).1 || (Expr.namesLocalF P ks v).1 || (AtomicOrder.namesLocalF P ks o).1, by simp [AtomicLowering.namesLocal, (Expr.namesLocalF P ks p).2, (Expr.namesLocalF P ks v).2, (AtomicOrder.namesLocalF P ks o).2]⟩
  | .compareExchange f p e d _ so fo t =>
    ⟨false || P t.name || (Expr.namesLocalF P ks p).1 || (Expr.namesLocalF P ks e).1 || (Expr.namesLocalF P ks d).1 || (AtomicOrder.namesLocalF P ks so).1 || (AtomicOrder.namesLocalF P ks fo).1, by simp [AtomicLowering.namesLocal, (Expr.namesLocalF P ks p).2, (Expr.namesLocalF P ks e).2, (Expr.namesLocalF P ks d).2, (AtomicOrder.namesLocalF P ks so).2, (AtomicOrder.namesLocalF P ks fo).2]⟩
  | .rmwLoop l c _ obj v _ o _ _ ot pt vt t1 t2 =>
    ⟨false || ot.any (P ·.name) || pt.any (P ·.name) || vt.any (P ·.name) || P t1.name || P t2.name || (Expr.namesLocalF P ks obj).1 || (Expr.namesLocalF P ks v).1 || (AtomicOrder.namesLocalF P ks o).1, by simp [AtomicLowering.namesLocal, (Expr.namesLocalF P ks obj).2, (Expr.namesLocalF P ks v).2, (AtomicOrder.namesLocalF P ks o).2]⟩
  | .syncCas obj old new _ t lib =>
    ⟨P t.name || (lib.any fun (_, _, t2) => P t2.name) || (Expr.namesLocalF P ks obj).1 || (Expr.namesLocalF P ks old).1 || (Expr.namesLocalF P ks new).1, by simp [AtomicLowering.namesLocal, (Expr.namesLocalF P ks obj).2, (Expr.namesLocalF P ks old).2, (Expr.namesLocalF P ks new).2]⟩
  | .syncValLoop l c p d _ dt v eq =>
    ⟨false || dt.any (P ·.name) || P v.name || (Expr.namesLocalF P ks p).1 || (Expr.namesLocalF P ks d).1 || (Expr.namesLocalF P ks eq).1, by simp [AtomicLowering.namesLocal, (Expr.namesLocalF P ks p).2, (Expr.namesLocalF P ks d).2, (Expr.namesLocalF P ks eq).2]⟩
  | .unseq ⟨ops⟩ inner =>
    ⟨(AtomicLowering.namesLocalOpsF P ks ops).1 || (AtomicLowering.namesLocalF P ks inner).1, by simp [AtomicLowering.namesLocal, (AtomicLowering.namesLocalOpsF P ks ops).2, (AtomicLowering.namesLocalF P ks inner).2]⟩
  | .withPre pre inner =>
    ⟨(Expr.namesLocalF P ks pre).1 || (AtomicLowering.namesLocalF P ks inner).1, by simp [AtomicLowering.namesLocal, (Expr.namesLocalF P ks pre).2, (AtomicLowering.namesLocalF P ks inner).2]⟩
termination_by structural x => x
def AtomicLowering.namesLocalOpsF (P : String → Bool) (ks : KnownLocal P) :
    (x : List (Expr × Option LocalDecl)) → {b : Bool // b = AtomicLowering.namesLocalOps P x}
  | [] =>
    ⟨false, by simp [AtomicLowering.namesLocalOps]⟩
  | (e, t) :: ops =>
    ⟨(Expr.namesLocalF P ks e).1 || t.any (P ·.name) || (AtomicLowering.namesLocalOpsF P ks ops).1, by simp [AtomicLowering.namesLocalOps, (Expr.namesLocalF P ks e).2, (AtomicLowering.namesLocalOpsF P ks ops).2]⟩
termination_by structural x => x
def AtomicOrder.namesLocalF (P : String → Bool) (ks : KnownLocal P) :
    (x : AtomicOrder) → {b : Bool // b = AtomicOrder.namesLocal P x}
  | .const _ =>
    ⟨false, by simp [AtomicOrder.namesLocal]⟩
  | .runtime e =>
    ⟨(Expr.namesLocalF P ks e).1, by simp [AtomicOrder.namesLocal, (Expr.namesLocalF P ks e).2]⟩
termination_by structural x => x
def Expr.namesLocalOF (P : String → Bool) (ks : KnownLocal P) :
    (x : Option Expr) → {b : Bool // b = Expr.namesLocalO P x}
  | none =>
    ⟨false, by simp [Expr.namesLocalO]⟩
  | some e =>
    ⟨(Expr.namesLocalF P ks e).1, by simp [Expr.namesLocalO, (Expr.namesLocalF P ks e).2]⟩
termination_by structural x => x
def Expr.namesLocalLF (P : String → Bool) (ks : KnownLocal P) :
    (x : List Expr) → {b : Bool // b = Expr.namesLocalL P x}
  | [] =>
    ⟨false, by simp [Expr.namesLocalL]⟩
  | e :: es =>
    ⟨(Expr.namesLocalF P ks e).1 || (Expr.namesLocalLF P ks es).1, by simp [Expr.namesLocalL, (Expr.namesLocalF P ks e).2, (Expr.namesLocalLF P ks es).2]⟩
termination_by structural x => x
def InitStep.namesLocalLF (P : String → Bool) (ks : KnownLocal P) :
    (x : List InitStep) → {b : Bool // b = InitStep.namesLocalL P x}
  | [] =>
    ⟨false, by simp [InitStep.namesLocalL]⟩
  | .store _ v :: ss =>
    ⟨(Expr.namesLocalF P ks v).1 || (InitStep.namesLocalLF P ks ss).1, by simp [InitStep.namesLocalL, (Expr.namesLocalF P ks v).2, (InitStep.namesLocalLF P ks ss).2]⟩
  | .zero _ :: ss | .string _ _ _ :: ss =>
    ⟨(InitStep.namesLocalLF P ks ss).1, by simp [InitStep.namesLocalL, (InitStep.namesLocalLF P ks ss).2]⟩
termination_by structural x => x
def Init.namesLocalF (P : String → Bool) (ks : KnownLocal P) :
    (x : Init) → {b : Bool // b = Init.namesLocal P x}
  | .none | .empty .. | .string .. =>
    ⟨false, by simp [Init.namesLocal]⟩
  | .expr e _ | .scalar e _ _ _ =>
    ⟨(Expr.namesLocalF P ks e).1, by simp [Init.namesLocal, (Expr.namesLocalF P ks e).2]⟩
  | .rangeValue t e _ =>
    ⟨P t.name || (Expr.namesLocalF P ks e).1, by simp [Init.namesLocal, (Expr.namesLocalF P ks e).2]⟩
  | .steps ⟨ss⟩ =>
    ⟨(InitStep.namesLocalLF P ks ss).1, by simp [Init.namesLocal, (InitStep.namesLocalLF P ks ss).2]⟩
  | .list ⟨items⟩ _ _ =>
    ⟨(InitItem.namesLocalLF P ks items).1, by simp [Init.namesLocal, (InitItem.namesLocalLF P ks items).2]⟩
  | .compound _ _ _ i =>
    ⟨(Init.namesLocalF P ks i).1, by simp [Init.namesLocal, (Init.namesLocalF P ks i).2]⟩
termination_by structural x => x
def InitItem.namesLocalLF (P : String → Bool) (ks : KnownLocal P) :
    (x : List InitItem) → {b : Bool // b = InitItem.namesLocalL P x}
  | [] =>
    ⟨false, by simp [InitItem.namesLocalL]⟩
  | .mk _ _ x o _ _ :: is =>
    ⟨(o == .live && (Init.namesLocalF P ks x).1) || (InitItem.namesLocalLF P ks is).1, by simp [InitItem.namesLocalL, (Init.namesLocalF P ks x).2, (InitItem.namesLocalLF P ks is).2]⟩
termination_by structural x => x
def Stmt.namesLocalF (P : String → Bool) (ks : KnownLocal P) :
    (x : Stmt) → {b : Bool // b = Stmt.namesLocal P x}
  | .expr e =>
    ⟨(Expr.namesLocalF P ks e).1, by simp [Stmt.namesLocal, (Expr.namesLocalF P ks e).2]⟩
  | .init _ ⟨steps⟩ =>
    ⟨(InitStep.namesLocalLF P ks steps).1, by simp [Stmt.namesLocal, (InitStep.namesLocalLF P ks steps).2]⟩
  | .initObject _ _ init =>
    ⟨(Init.namesLocalF P ks init).1, by simp [Stmt.namesLocal, (Init.namesLocalF P ks init).2]⟩
  | .block _ ⟨body⟩ | .seq ⟨body⟩ =>
    ⟨(Stmt.namesLocalLF P ks body).1, by simp [Stmt.namesLocal, (Stmt.namesLocalLF P ks body).2]⟩
  | .ite c a (some b) =>
    ⟨(Expr.namesLocalF P ks c).1 || (Stmt.namesLocalF P ks a).1 || (Stmt.namesLocalF P ks b).1, by simp [Stmt.namesLocal, (Expr.namesLocalF P ks c).2, (Stmt.namesLocalF P ks a).2, (Stmt.namesLocalF P ks b).2]⟩
  | .ite c a none =>
    ⟨(Expr.namesLocalF P ks c).1 || (Stmt.namesLocalF P ks a).1, by simp [Stmt.namesLocal, (Expr.namesLocalF P ks c).2, (Stmt.namesLocalF P ks a).2]⟩
  | .while c s | .switch c s =>
    ⟨(Expr.namesLocalF P ks c).1 || (Stmt.namesLocalF P ks s).1, by simp [Stmt.namesLocal, (Expr.namesLocalF P ks c).2, (Stmt.namesLocalF P ks s).2]⟩
  | .doWhile s c =>
    ⟨(Stmt.namesLocalF P ks s).1 || (Expr.namesLocalF P ks c).1, by simp [Stmt.namesLocal, (Stmt.namesLocalF P ks s).2, (Expr.namesLocalF P ks c).2]⟩
  | .for c st s _ =>
    ⟨(Expr.namesLocalOF P ks c).1 || (Expr.namesLocalOF P ks st).1 || (Stmt.namesLocalF P ks s).1, by simp [Stmt.namesLocal, (Expr.namesLocalOF P ks c).2, (Expr.namesLocalOF P ks st).2, (Stmt.namesLocalF P ks s).2]⟩
  | .case _ _ s | .default s | .label _ s =>
    ⟨(Stmt.namesLocalF P ks s).1, by simp [Stmt.namesLocal, (Stmt.namesLocalF P ks s).2]⟩
  | .ret e =>
    ⟨(Expr.namesLocalOF P ks e).1, by simp [Stmt.namesLocal, (Expr.namesLocalOF P ks e).2]⟩
  | .computedGoto e =>
    ⟨(Expr.namesLocalF P ks e).1, by simp [Stmt.namesLocal, (Expr.namesLocalF P ks e).2]⟩
  | .goto _ | .break | .continue | .null | .vmStatic .. | .typedef .. | .pragma _ | .declare _ =>
    ⟨false, by simp [Stmt.namesLocal]⟩
  | .vlaBound _ e _ | .vlaAlloc _ e _ | .typeofOperand _ e =>
    ⟨(Expr.namesLocalF P ks e).1, by simp [Stmt.namesLocal, (Expr.namesLocalF P ks e).2]⟩
  | .vlaObject _ t _ _ _ =>
    ⟨typeNamesBound P t.ty, by simp [Stmt.namesLocal]⟩
  | .asm _ ⟨outs⟩ ⟨ins⟩ =>
    ⟨(Expr.namesLocalLF P ks outs).1 || (Expr.namesLocalLF P ks ins).1, by simp [Stmt.namesLocal, (Expr.namesLocalLF P ks outs).2, (Expr.namesLocalLF P ks ins).2]⟩
termination_by structural x => x
def Stmt.namesLocalLF (P : String → Bool) (ks : KnownLocal P) :
    (x : List Stmt) → {b : Bool // b = Stmt.namesLocalL P x}
  | [] =>
    ⟨false, by simp [Stmt.namesLocalL]⟩
  | s :: ss =>
    ⟨(Stmt.namesLocalF P ks s).1 || (Stmt.namesLocalLF P ks ss).1, by simp [Stmt.namesLocalL, (Stmt.namesLocalF P ks s).2, (Stmt.namesLocalLF P ks ss).2]⟩
termination_by structural x => x
end

/-- `Expr.namesLocal`, as the compiled code computes it. -/
def Expr.namesLocalFast (P : String → Bool) (x : Expr) : Bool := (Expr.namesLocalF P [] x).1
@[csimp] theorem Expr.namesLocal_eq_fast : @Expr.namesLocal = @Expr.namesLocalFast := by
  funext P x; exact (Expr.namesLocalF P [] x).2.symm
/-- `ExprNode.namesLocal`, as the compiled code computes it. -/
def ExprNode.namesLocalFast (P : String → Bool) (x : ExprNode) : Bool := (ExprNode.namesLocalF P [] x).1
@[csimp] theorem ExprNode.namesLocal_eq_fast : @ExprNode.namesLocal = @ExprNode.namesLocalFast := by
  funext P x; exact (ExprNode.namesLocalF P [] x).2.symm
/-- `AtomicLowering.namesLocal`, as the compiled code computes it. -/
def AtomicLowering.namesLocalFast (P : String → Bool) (x : AtomicLowering) : Bool := (AtomicLowering.namesLocalF P [] x).1
@[csimp] theorem AtomicLowering.namesLocal_eq_fast : @AtomicLowering.namesLocal = @AtomicLowering.namesLocalFast := by
  funext P x; exact (AtomicLowering.namesLocalF P [] x).2.symm
/-- `AtomicLowering.namesLocalOps`, as the compiled code computes it. -/
def AtomicLowering.namesLocalOpsFast (P : String → Bool) (x : List (Expr × Option LocalDecl)) : Bool := (AtomicLowering.namesLocalOpsF P [] x).1
@[csimp] theorem AtomicLowering.namesLocalOps_eq_fast : @AtomicLowering.namesLocalOps = @AtomicLowering.namesLocalOpsFast := by
  funext P x; exact (AtomicLowering.namesLocalOpsF P [] x).2.symm
/-- `AtomicOrder.namesLocal`, as the compiled code computes it. -/
def AtomicOrder.namesLocalFast (P : String → Bool) (x : AtomicOrder) : Bool := (AtomicOrder.namesLocalF P [] x).1
@[csimp] theorem AtomicOrder.namesLocal_eq_fast : @AtomicOrder.namesLocal = @AtomicOrder.namesLocalFast := by
  funext P x; exact (AtomicOrder.namesLocalF P [] x).2.symm
/-- `Expr.namesLocalO`, as the compiled code computes it. -/
def Expr.namesLocalOFast (P : String → Bool) (x : Option Expr) : Bool := (Expr.namesLocalOF P [] x).1
@[csimp] theorem Expr.namesLocalO_eq_fast : @Expr.namesLocalO = @Expr.namesLocalOFast := by
  funext P x; exact (Expr.namesLocalOF P [] x).2.symm
/-- `Expr.namesLocalL`, as the compiled code computes it. -/
def Expr.namesLocalLFast (P : String → Bool) (x : List Expr) : Bool := (Expr.namesLocalLF P [] x).1
@[csimp] theorem Expr.namesLocalL_eq_fast : @Expr.namesLocalL = @Expr.namesLocalLFast := by
  funext P x; exact (Expr.namesLocalLF P [] x).2.symm
/-- `InitStep.namesLocalL`, as the compiled code computes it. -/
def InitStep.namesLocalLFast (P : String → Bool) (x : List InitStep) : Bool := (InitStep.namesLocalLF P [] x).1
@[csimp] theorem InitStep.namesLocalL_eq_fast : @InitStep.namesLocalL = @InitStep.namesLocalLFast := by
  funext P x; exact (InitStep.namesLocalLF P [] x).2.symm
/-- `Init.namesLocal`, as the compiled code computes it. -/
def Init.namesLocalFast (P : String → Bool) (x : Init) : Bool := (Init.namesLocalF P [] x).1
@[csimp] theorem Init.namesLocal_eq_fast : @Init.namesLocal = @Init.namesLocalFast := by
  funext P x; exact (Init.namesLocalF P [] x).2.symm
/-- `InitItem.namesLocalL`, as the compiled code computes it. -/
def InitItem.namesLocalLFast (P : String → Bool) (x : List InitItem) : Bool := (InitItem.namesLocalLF P [] x).1
@[csimp] theorem InitItem.namesLocalL_eq_fast : @InitItem.namesLocalL = @InitItem.namesLocalLFast := by
  funext P x; exact (InitItem.namesLocalLF P [] x).2.symm
/-- `Stmt.namesLocal`, as the compiled code computes it. -/
def Stmt.namesLocalFast (P : String → Bool) (x : Stmt) : Bool := (Stmt.namesLocalF P [] x).1
@[csimp] theorem Stmt.namesLocal_eq_fast : @Stmt.namesLocal = @Stmt.namesLocalFast := by
  funext P x; exact (Stmt.namesLocalF P [] x).2.symm
/-- `Stmt.namesLocalL`, as the compiled code computes it. -/
def Stmt.namesLocalLFast (P : String → Bool) (x : List Stmt) : Bool := (Stmt.namesLocalLF P [] x).1
@[csimp] theorem Stmt.namesLocalL_eq_fast : @Stmt.namesLocalL = @Stmt.namesLocalLFast := by
  funext P x; exact (Stmt.namesLocalLF P [] x).2.symm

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
  | .load f p _ o _ => LibFn.namesGlobal P f || false || Expr.namesGlobal P p || AtomicOrder.namesGlobal P o
  | .store f p v _ o _ _ => LibFn.namesGlobal P f || false || Expr.namesGlobal P p || Expr.namesGlobal P v ||
    AtomicOrder.namesGlobal P o
  | .exchange f p v _ o _ _ => LibFn.namesGlobal P f || false || Expr.namesGlobal P p || Expr.namesGlobal P v ||
    AtomicOrder.namesGlobal P o
  | .compareExchange f p e d _ so fo _ => LibFn.namesGlobal P f || false || Expr.namesGlobal P p || Expr.namesGlobal P e ||
    Expr.namesGlobal P d || AtomicOrder.namesGlobal P so || AtomicOrder.namesGlobal P fo
  | .rmwLoop l c _ obj v _ o _ _ _ _ _ _ _ => LibFn.namesGlobal P l || LibFn.namesGlobal P c || false || false ||
    Expr.namesGlobal P obj || Expr.namesGlobal P v || AtomicOrder.namesGlobal P o
  | .syncCas obj old new _ _ lib => false || (lib.any fun (f, _, _) => LibFn.namesGlobal P f) ||
    Expr.namesGlobal P obj || Expr.namesGlobal P old || Expr.namesGlobal P new
  | .syncValLoop l c p d _ _ _ eq => LibFn.namesGlobal P l || LibFn.namesGlobal P c || false || false || Expr.namesGlobal P p ||
    Expr.namesGlobal P d || Expr.namesGlobal P eq
  | .unseq ⟨ops⟩ inner => AtomicLowering.namesGlobalOps P ops || AtomicLowering.namesGlobal P inner
  | .withPre pre inner => Expr.namesGlobal P pre || AtomicLowering.namesGlobal P inner
def AtomicLowering.namesGlobalOps (P : String → Bool) : List (Expr × Option LocalDecl) → Bool
  | [] => false
  | (e, _) :: ops => Expr.namesGlobal P e || false || AtomicLowering.namesGlobalOps P ops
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
  | .rangeValue _ e _ => Expr.namesGlobal P e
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

/-- Expressions known not to name what `Expr.namesGlobal P` looks for: the
operands of an atomic compound assignment, which its lowering holds again
(#658). -/
abbrev KnownGlobal (P : String → Bool) := List {k : Expr // Expr.namesGlobal P k = false}

/-- The operands `l` and `r` of an atomic compound assignment, known not
to name. -/
def KnownGlobal.ofCompound (P : String → Bool) (l : Expr) (r : Option Expr)
    (hl : Expr.namesGlobal P l = false) (hr : Expr.namesGlobalO P r = false) : KnownGlobal P :=
  ⟨l, hl⟩ :: match r, hr with
    | some x, hr => [⟨x, by simpa [Expr.namesGlobalO] using hr⟩]
    | none, _ => []

/-! `Expr.namesGlobal` and the others, computed without walking twice the
operands of an atomic compound assignment, which its lowering holds again:
in the lowering, an expression that is one of them in memory (`skipKnown`)
is known not to name (#658). The definitions above, structural, are what a
proof unfolds and the kernel reduces; the compiled code runs these
instead (`@[csimp]`, proved equal). -/

mutual
def Expr.namesGlobalF (P : String → Bool) (ks : KnownGlobal P) :
    (x : Expr) → {b : Bool // b = Expr.namesGlobal P x}
  | e@h:(.mk n _ _ _ _) =>
    let r := skipKnown e ks fun _ =>
      ⟨(ExprNode.namesGlobalF P ks n).1, (ExprNode.namesGlobalF P ks n).2.trans (by rw [h]; rfl)⟩
    ⟨r.1, r.2.trans (congrArg (Expr.namesGlobal P) h)⟩
termination_by structural x => x
def ExprNode.namesGlobalF (P : String → Bool) (ks : KnownGlobal P) :
    (x : ExprNode) → {b : Bool // b = ExprNode.namesGlobal P x}
  | .paren e _ | .sizeofExpr _ e | .offsetof _ _ _ e | .typesCompatible _ _ _ _ e | .generic _ e _ _ _ | .alignofExpr _ e | .unevaluatedBounds _ e | .folded _ e | .foldedArgs _ e | .extension e | .plus e | .calleeWrappers _ e | .staticCompoundLit e | .realImag _ e =>
    ⟨ (Expr.namesGlobalF P ks e).1, by simp [ExprNode.namesGlobal, (Expr.namesGlobalF P ks e).2]⟩
  -- (The object, the operand and the operation.)
  | .atomicCompound _ l r a =>
    if h : ((Expr.namesGlobalF P ks l).1 || (Expr.namesGlobalOF P ks r).1) = true then
      ⟨true, by rw [(Expr.namesGlobalF P ks l).2, (Expr.namesGlobalOF P ks r).2] at h; simp [ExprNode.namesGlobal, h]⟩
    else
      have h2 := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr h)
      have hl : Expr.namesGlobal P l = false := by rw [← (Expr.namesGlobalF P ks l).2]; exact h2.1
      have hr : Expr.namesGlobalO P r = false := by rw [← (Expr.namesGlobalOF P ks r).2]; exact h2.2
      have ra := AtomicLowering.namesGlobalF P (KnownGlobal.ofCompound P l r hl hr) a
      ⟨ra.1, by rw [ra.2]; simp [ExprNode.namesGlobal, hl, hr]⟩
  | .atomicOp a =>
    ⟨(AtomicLowering.namesGlobalF P ks a).1, by simp [ExprNode.namesGlobal, (AtomicLowering.namesGlobalF P ks a).2]⟩
  -- (The evaluated arguments, and the rest of the value.)
  | .builtinCall _ ⟨args⟩ _ v =>
    match v with
    | .atomic a => ⟨(Expr.namesGlobalLF P ks args).1 || (AtomicLowering.namesGlobalF P ks a).1, by simp [ExprNode.namesGlobal, (Expr.namesGlobalLF P ks args).2, (AtomicLowering.namesGlobalF P ks a).2]⟩
    | .libCall (.global s _) _ _ => ⟨P s || (Expr.namesGlobalLF P ks args).1, by simp [ExprNode.namesGlobal, (Expr.namesGlobalLF P ks args).2]⟩
    | .libCall (.local _) _ _ => ⟨(Expr.namesGlobalLF P ks args).1, by simp [ExprNode.namesGlobal, (Expr.namesGlobalLF P ks args).2]⟩
    | .arg _ | .sequencedArg _ _ | .intConst _ | .floatConst _ =>
      ⟨(Expr.namesGlobalLF P ks args).1, by simp [ExprNode.namesGlobal, (Expr.namesGlobalLF P ks args).2]⟩
  -- (The library function called.)
  | .vlaSizeofExpr x sz ev =>
    ⟨(ev && (Expr.namesGlobalF P ks x).1) || (Expr.namesGlobalF P ks sz).1, by simp [ExprNode.namesGlobal, (Expr.namesGlobalF P ks x).2, (Expr.namesGlobalF P ks sz).2]⟩
  | .var (.global n _) => ⟨P n, by simp [ExprNode.namesGlobal]⟩
  | .var (.local _) => ⟨false, by simp [ExprNode.namesGlobal]⟩
  | .intConst _ | .enumConst .. | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType .. | .alignofType .. | .labelAddr .. =>
    ⟨false, by simp [ExprNode.namesGlobal]⟩
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _ | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e | .atomicLoad e _ _ =>
    ⟨ (Expr.namesGlobalF P ks e).1, by simp [ExprNode.namesGlobal, (Expr.namesGlobalF P ks e).2]⟩
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _ | .intPtrAddAssign a b _ _ | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _ =>
    ⟨ (Expr.namesGlobalF P ks a).1 || (Expr.namesGlobalF P ks b).1, by simp [ExprNode.namesGlobal, (Expr.namesGlobalF P ks a).2, (Expr.namesGlobalF P ks b).2]⟩
  | .cond a b c | .atomicCompareExchange a b c _ _ _ _ _ | .vmPtrAdd a b c _ | .vmPtrDiff a b c =>
    ⟨ (Expr.namesGlobalF P ks a).1 || (Expr.namesGlobalF P ks b).1 || (Expr.namesGlobalF P ks c).1, by simp [ExprNode.namesGlobal, (Expr.namesGlobalF P ks a).2, (Expr.namesGlobalF P ks b).2, (Expr.namesGlobalF P ks c).2]⟩
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
    ⟨ (Expr.namesGlobalF P ks a).1 || (Expr.namesGlobalF P ks b).1, by simp [ExprNode.namesGlobal, (Expr.namesGlobalF P ks a).2, (Expr.namesGlobalF P ks b).2]⟩
  | .vmPtrCompoundAssign a b c _ =>
    ⟨ (Expr.namesGlobalF P ks a).1 || (Expr.namesGlobalF P ks b).1 || (Expr.namesGlobalF P ks c).1, by simp [ExprNode.namesGlobal, (Expr.namesGlobalF P ks a).2, (Expr.namesGlobalF P ks b).2, (Expr.namesGlobalF P ks c).2]⟩
  | .atomicFence _ | .atomicSignalFence _ =>
    ⟨false, by simp [ExprNode.namesGlobal]⟩
  | .call f ⟨args⟩ _ _ =>
    ⟨(Expr.namesGlobalF P ks f).1 || (Expr.namesGlobalLF P ks args).1, by simp [ExprNode.namesGlobal, (Expr.namesGlobalF P ks f).2, (Expr.namesGlobalLF P ks args).2]⟩
  | .builtin _ ⟨args⟩ _ _ =>
    ⟨(Expr.namesGlobalLF P ks args).1, by simp [ExprNode.namesGlobal, (Expr.namesGlobalLF P ks args).2]⟩
  | .compoundLit _ init _ =>
    ⟨(Init.namesGlobalF P ks init).1, by simp [ExprNode.namesGlobal, (Init.namesGlobalF P ks init).2]⟩
  | .stmtExpr _ ⟨body⟩ v =>
    ⟨(Stmt.namesGlobalLF P ks body).1 || (Expr.namesGlobalOF P ks v).1, by simp [ExprNode.namesGlobal, (Stmt.namesGlobalLF P ks body).2, (Expr.namesGlobalOF P ks v).2]⟩
  | .stmtExprValue e _ ⟨after⟩ =>
    ⟨(Expr.namesGlobalF P ks e).1 || (Stmt.namesGlobalLF P ks after).1, by simp [ExprNode.namesGlobal, (Expr.namesGlobalF P ks e).2, (Stmt.namesGlobalLF P ks after).2]⟩
  | .vaListCopy e _ =>
    ⟨(Expr.namesGlobalF P ks e).1, by simp [ExprNode.namesGlobal, (Expr.namesGlobalF P ks e).2]⟩
  | .vmTypeName ⟨pre⟩ x =>
    ⟨(Stmt.namesGlobalLF P ks pre).1 || (Expr.namesGlobalF P ks x).1, by simp [ExprNode.namesGlobal, (Stmt.namesGlobalLF P ks pre).2, (Expr.namesGlobalF P ks x).2]⟩
termination_by structural x => x
def AtomicLowering.namesGlobalF (P : String → Bool) (ks : KnownGlobal P) :
    (x : AtomicLowering) → {b : Bool // b = AtomicLowering.namesGlobal P x}
  | .native e =>
    ⟨(Expr.namesGlobalF P ks e).1, by simp [AtomicLowering.namesGlobal, (Expr.namesGlobalF P ks e).2]⟩
  | .libCall f ⟨args⟩ =>
    ⟨LibFn.namesGlobal P f || (Expr.namesGlobalLF P ks args).1, by simp [AtomicLowering.namesGlobal, (Expr.namesGlobalLF P ks args).2]⟩
  | .load f p _ o t =>
    ⟨LibFn.namesGlobal P f || false || (Expr.namesGlobalF P ks p).1 || (AtomicOrder.namesGlobalF P ks o).1, by simp [AtomicLowering.namesGlobal, (Expr.namesGlobalF P ks p).2, (AtomicOrder.namesGlobalF P ks o).2]⟩
  | .store f p v _ o t _ =>
    ⟨LibFn.namesGlobal P f || false || (Expr.namesGlobalF P ks p).1 || (Expr.namesGlobalF P ks v).1 || (AtomicOrder.namesGlobalF P ks o).1, by simp [AtomicLowering.namesGlobal, (Expr.namesGlobalF P ks p).2, (Expr.namesGlobalF P ks v).2, (AtomicOrder.namesGlobalF P ks o).2]⟩
  | .exchange f p v _ o t1 t2 =>
    ⟨LibFn.namesGlobal P f || false || (Expr.namesGlobalF P ks p).1 || (Expr.namesGlobalF P ks v).1 || (AtomicOrder.namesGlobalF P ks o).1, by simp [AtomicLowering.namesGlobal, (Expr.namesGlobalF P ks p).2, (Expr.namesGlobalF P ks v).2, (AtomicOrder.namesGlobalF P ks o).2]⟩
  | .compareExchange f p e d _ so fo t =>
    ⟨LibFn.namesGlobal P f || false || (Expr.namesGlobalF P ks p).1 || (Expr.namesGlobalF P ks e).1 || (Expr.namesGlobalF P ks d).1 || (AtomicOrder.namesGlobalF P ks so).1 || (AtomicOrder.namesGlobalF P ks fo).1, by simp [AtomicLowering.namesGlobal, (Expr.namesGlobalF P ks p).2, (Expr.namesGlobalF P ks e).2, (Expr.namesGlobalF P ks d).2, (AtomicOrder.namesGlobalF P ks so).2, (AtomicOrder.namesGlobalF P ks fo).2]⟩
  | .rmwLoop l c _ obj v _ o _ _ ot pt vt t1 t2 =>
    ⟨LibFn.namesGlobal P l || LibFn.namesGlobal P c || false || false || (Expr.namesGlobalF P ks obj).1 || (Expr.namesGlobalF P ks v).1 || (AtomicOrder.namesGlobalF P ks o).1, by simp [AtomicLowering.namesGlobal, (Expr.namesGlobalF P ks obj).2, (Expr.namesGlobalF P ks v).2, (AtomicOrder.namesGlobalF P ks o).2]⟩
  | .syncCas obj old new _ t lib =>
    ⟨false || (lib.any fun (f, _, _) => LibFn.namesGlobal P f) || (Expr.namesGlobalF P ks obj).1 || (Expr.namesGlobalF P ks old).1 || (Expr.namesGlobalF P ks new).1, by simp [AtomicLowering.namesGlobal, (Expr.namesGlobalF P ks obj).2, (Expr.namesGlobalF P ks old).2, (Expr.namesGlobalF P ks new).2]⟩
  | .syncValLoop l c p d _ dt v eq =>
    ⟨LibFn.namesGlobal P l || LibFn.namesGlobal P c || false || false || (Expr.namesGlobalF P ks p).1 || (Expr.namesGlobalF P ks d).1 || (Expr.namesGlobalF P ks eq).1, by simp [AtomicLowering.namesGlobal, (Expr.namesGlobalF P ks p).2, (Expr.namesGlobalF P ks d).2, (Expr.namesGlobalF P ks eq).2]⟩
  | .unseq ⟨ops⟩ inner =>
    ⟨(AtomicLowering.namesGlobalOpsF P ks ops).1 || (AtomicLowering.namesGlobalF P ks inner).1, by simp [AtomicLowering.namesGlobal, (AtomicLowering.namesGlobalOpsF P ks ops).2, (AtomicLowering.namesGlobalF P ks inner).2]⟩
  | .withPre pre inner =>
    ⟨(Expr.namesGlobalF P ks pre).1 || (AtomicLowering.namesGlobalF P ks inner).1, by simp [AtomicLowering.namesGlobal, (Expr.namesGlobalF P ks pre).2, (AtomicLowering.namesGlobalF P ks inner).2]⟩
termination_by structural x => x
def AtomicLowering.namesGlobalOpsF (P : String → Bool) (ks : KnownGlobal P) :
    (x : List (Expr × Option LocalDecl)) → {b : Bool // b = AtomicLowering.namesGlobalOps P x}
  | [] =>
    ⟨false, by simp [AtomicLowering.namesGlobalOps]⟩
  | (e, t) :: ops =>
    ⟨(Expr.namesGlobalF P ks e).1 || false || (AtomicLowering.namesGlobalOpsF P ks ops).1, by simp [AtomicLowering.namesGlobalOps, (Expr.namesGlobalF P ks e).2, (AtomicLowering.namesGlobalOpsF P ks ops).2]⟩
termination_by structural x => x
def AtomicOrder.namesGlobalF (P : String → Bool) (ks : KnownGlobal P) :
    (x : AtomicOrder) → {b : Bool // b = AtomicOrder.namesGlobal P x}
  | .const _ =>
    ⟨false, by simp [AtomicOrder.namesGlobal]⟩
  | .runtime e =>
    ⟨(Expr.namesGlobalF P ks e).1, by simp [AtomicOrder.namesGlobal, (Expr.namesGlobalF P ks e).2]⟩
termination_by structural x => x
def Expr.namesGlobalOF (P : String → Bool) (ks : KnownGlobal P) :
    (x : Option Expr) → {b : Bool // b = Expr.namesGlobalO P x}
  | none =>
    ⟨false, by simp [Expr.namesGlobalO]⟩
  | some e =>
    ⟨(Expr.namesGlobalF P ks e).1, by simp [Expr.namesGlobalO, (Expr.namesGlobalF P ks e).2]⟩
termination_by structural x => x
def Expr.namesGlobalLF (P : String → Bool) (ks : KnownGlobal P) :
    (x : List Expr) → {b : Bool // b = Expr.namesGlobalL P x}
  | [] =>
    ⟨false, by simp [Expr.namesGlobalL]⟩
  | e :: es =>
    ⟨(Expr.namesGlobalF P ks e).1 || (Expr.namesGlobalLF P ks es).1, by simp [Expr.namesGlobalL, (Expr.namesGlobalF P ks e).2, (Expr.namesGlobalLF P ks es).2]⟩
termination_by structural x => x
def InitStep.namesGlobalLF (P : String → Bool) (ks : KnownGlobal P) :
    (x : List InitStep) → {b : Bool // b = InitStep.namesGlobalL P x}
  | [] =>
    ⟨false, by simp [InitStep.namesGlobalL]⟩
  | .store _ v :: ss =>
    ⟨(Expr.namesGlobalF P ks v).1 || (InitStep.namesGlobalLF P ks ss).1, by simp [InitStep.namesGlobalL, (Expr.namesGlobalF P ks v).2, (InitStep.namesGlobalLF P ks ss).2]⟩
  | .zero _ :: ss | .string _ _ _ :: ss =>
    ⟨(InitStep.namesGlobalLF P ks ss).1, by simp [InitStep.namesGlobalL, (InitStep.namesGlobalLF P ks ss).2]⟩
termination_by structural x => x
def Init.namesGlobalF (P : String → Bool) (ks : KnownGlobal P) :
    (x : Init) → {b : Bool // b = Init.namesGlobal P x}
  | .none | .empty .. | .string .. =>
    ⟨false, by simp [Init.namesGlobal]⟩
  | .expr e _ | .scalar e _ _ _ =>
    ⟨(Expr.namesGlobalF P ks e).1, by simp [Init.namesGlobal, (Expr.namesGlobalF P ks e).2]⟩
  | .rangeValue t e _ =>
    ⟨(Expr.namesGlobalF P ks e).1, by simp [Init.namesGlobal, (Expr.namesGlobalF P ks e).2]⟩
  | .steps ⟨ss⟩ =>
    ⟨(InitStep.namesGlobalLF P ks ss).1, by simp [Init.namesGlobal, (InitStep.namesGlobalLF P ks ss).2]⟩
  | .list ⟨items⟩ _ _ =>
    ⟨(InitItem.namesGlobalLF P ks items).1, by simp [Init.namesGlobal, (InitItem.namesGlobalLF P ks items).2]⟩
  | .compound _ _ _ i =>
    ⟨(Init.namesGlobalF P ks i).1, by simp [Init.namesGlobal, (Init.namesGlobalF P ks i).2]⟩
termination_by structural x => x
def InitItem.namesGlobalLF (P : String → Bool) (ks : KnownGlobal P) :
    (x : List InitItem) → {b : Bool // b = InitItem.namesGlobalL P x}
  | [] =>
    ⟨false, by simp [InitItem.namesGlobalL]⟩
  | .mk _ _ x o _ _ :: is =>
    ⟨(o == .live && (Init.namesGlobalF P ks x).1) || (InitItem.namesGlobalLF P ks is).1, by simp [InitItem.namesGlobalL, (Init.namesGlobalF P ks x).2, (InitItem.namesGlobalLF P ks is).2]⟩
termination_by structural x => x
def Stmt.namesGlobalF (P : String → Bool) (ks : KnownGlobal P) :
    (x : Stmt) → {b : Bool // b = Stmt.namesGlobal P x}
  | .expr e =>
    ⟨(Expr.namesGlobalF P ks e).1, by simp [Stmt.namesGlobal, (Expr.namesGlobalF P ks e).2]⟩
  | .init _ ⟨steps⟩ =>
    ⟨(InitStep.namesGlobalLF P ks steps).1, by simp [Stmt.namesGlobal, (InitStep.namesGlobalLF P ks steps).2]⟩
  | .initObject _ _ init =>
    ⟨(Init.namesGlobalF P ks init).1, by simp [Stmt.namesGlobal, (Init.namesGlobalF P ks init).2]⟩
  | .block _ ⟨body⟩ | .seq ⟨body⟩ =>
    ⟨(Stmt.namesGlobalLF P ks body).1, by simp [Stmt.namesGlobal, (Stmt.namesGlobalLF P ks body).2]⟩
  | .ite c a (some b) =>
    ⟨(Expr.namesGlobalF P ks c).1 || (Stmt.namesGlobalF P ks a).1 || (Stmt.namesGlobalF P ks b).1, by simp [Stmt.namesGlobal, (Expr.namesGlobalF P ks c).2, (Stmt.namesGlobalF P ks a).2, (Stmt.namesGlobalF P ks b).2]⟩
  | .ite c a none =>
    ⟨(Expr.namesGlobalF P ks c).1 || (Stmt.namesGlobalF P ks a).1, by simp [Stmt.namesGlobal, (Expr.namesGlobalF P ks c).2, (Stmt.namesGlobalF P ks a).2]⟩
  | .while c s | .switch c s =>
    ⟨(Expr.namesGlobalF P ks c).1 || (Stmt.namesGlobalF P ks s).1, by simp [Stmt.namesGlobal, (Expr.namesGlobalF P ks c).2, (Stmt.namesGlobalF P ks s).2]⟩
  | .doWhile s c =>
    ⟨(Stmt.namesGlobalF P ks s).1 || (Expr.namesGlobalF P ks c).1, by simp [Stmt.namesGlobal, (Stmt.namesGlobalF P ks s).2, (Expr.namesGlobalF P ks c).2]⟩
  | .for c st s _ =>
    ⟨(Expr.namesGlobalOF P ks c).1 || (Expr.namesGlobalOF P ks st).1 || (Stmt.namesGlobalF P ks s).1, by simp [Stmt.namesGlobal, (Expr.namesGlobalOF P ks c).2, (Expr.namesGlobalOF P ks st).2, (Stmt.namesGlobalF P ks s).2]⟩
  | .case _ _ s | .default s | .label _ s =>
    ⟨(Stmt.namesGlobalF P ks s).1, by simp [Stmt.namesGlobal, (Stmt.namesGlobalF P ks s).2]⟩
  | .ret e =>
    ⟨(Expr.namesGlobalOF P ks e).1, by simp [Stmt.namesGlobal, (Expr.namesGlobalOF P ks e).2]⟩
  | .computedGoto e =>
    ⟨(Expr.namesGlobalF P ks e).1, by simp [Stmt.namesGlobal, (Expr.namesGlobalF P ks e).2]⟩
  | .goto _ | .break | .continue | .null | .vmStatic .. | .typedef .. | .pragma _ =>
    ⟨false, by simp [Stmt.namesGlobal]⟩
  | .vlaBound _ e _ | .vlaAlloc _ e _ | .typeofOperand _ e =>
    ⟨(Expr.namesGlobalF P ks e).1, by simp [Stmt.namesGlobal, (Expr.namesGlobalF P ks e).2]⟩
  | .vlaObject .. | .declare _ =>
    ⟨false, by simp [Stmt.namesGlobal]⟩
  | .asm _ ⟨outs⟩ ⟨ins⟩ =>
    ⟨(Expr.namesGlobalLF P ks outs).1 || (Expr.namesGlobalLF P ks ins).1, by simp [Stmt.namesGlobal, (Expr.namesGlobalLF P ks outs).2, (Expr.namesGlobalLF P ks ins).2]⟩
termination_by structural x => x
def Stmt.namesGlobalLF (P : String → Bool) (ks : KnownGlobal P) :
    (x : List Stmt) → {b : Bool // b = Stmt.namesGlobalL P x}
  | [] =>
    ⟨false, by simp [Stmt.namesGlobalL]⟩
  | s :: ss =>
    ⟨(Stmt.namesGlobalF P ks s).1 || (Stmt.namesGlobalLF P ks ss).1, by simp [Stmt.namesGlobalL, (Stmt.namesGlobalF P ks s).2, (Stmt.namesGlobalLF P ks ss).2]⟩
termination_by structural x => x
end

/-- `Expr.namesGlobal`, as the compiled code computes it. -/
def Expr.namesGlobalFast (P : String → Bool) (x : Expr) : Bool := (Expr.namesGlobalF P [] x).1
@[csimp] theorem Expr.namesGlobal_eq_fast : @Expr.namesGlobal = @Expr.namesGlobalFast := by
  funext P x; exact (Expr.namesGlobalF P [] x).2.symm
/-- `ExprNode.namesGlobal`, as the compiled code computes it. -/
def ExprNode.namesGlobalFast (P : String → Bool) (x : ExprNode) : Bool := (ExprNode.namesGlobalF P [] x).1
@[csimp] theorem ExprNode.namesGlobal_eq_fast : @ExprNode.namesGlobal = @ExprNode.namesGlobalFast := by
  funext P x; exact (ExprNode.namesGlobalF P [] x).2.symm
/-- `AtomicLowering.namesGlobal`, as the compiled code computes it. -/
def AtomicLowering.namesGlobalFast (P : String → Bool) (x : AtomicLowering) : Bool := (AtomicLowering.namesGlobalF P [] x).1
@[csimp] theorem AtomicLowering.namesGlobal_eq_fast : @AtomicLowering.namesGlobal = @AtomicLowering.namesGlobalFast := by
  funext P x; exact (AtomicLowering.namesGlobalF P [] x).2.symm
/-- `AtomicLowering.namesGlobalOps`, as the compiled code computes it. -/
def AtomicLowering.namesGlobalOpsFast (P : String → Bool) (x : List (Expr × Option LocalDecl)) : Bool := (AtomicLowering.namesGlobalOpsF P [] x).1
@[csimp] theorem AtomicLowering.namesGlobalOps_eq_fast : @AtomicLowering.namesGlobalOps = @AtomicLowering.namesGlobalOpsFast := by
  funext P x; exact (AtomicLowering.namesGlobalOpsF P [] x).2.symm
/-- `AtomicOrder.namesGlobal`, as the compiled code computes it. -/
def AtomicOrder.namesGlobalFast (P : String → Bool) (x : AtomicOrder) : Bool := (AtomicOrder.namesGlobalF P [] x).1
@[csimp] theorem AtomicOrder.namesGlobal_eq_fast : @AtomicOrder.namesGlobal = @AtomicOrder.namesGlobalFast := by
  funext P x; exact (AtomicOrder.namesGlobalF P [] x).2.symm
/-- `Expr.namesGlobalO`, as the compiled code computes it. -/
def Expr.namesGlobalOFast (P : String → Bool) (x : Option Expr) : Bool := (Expr.namesGlobalOF P [] x).1
@[csimp] theorem Expr.namesGlobalO_eq_fast : @Expr.namesGlobalO = @Expr.namesGlobalOFast := by
  funext P x; exact (Expr.namesGlobalOF P [] x).2.symm
/-- `Expr.namesGlobalL`, as the compiled code computes it. -/
def Expr.namesGlobalLFast (P : String → Bool) (x : List Expr) : Bool := (Expr.namesGlobalLF P [] x).1
@[csimp] theorem Expr.namesGlobalL_eq_fast : @Expr.namesGlobalL = @Expr.namesGlobalLFast := by
  funext P x; exact (Expr.namesGlobalLF P [] x).2.symm
/-- `InitStep.namesGlobalL`, as the compiled code computes it. -/
def InitStep.namesGlobalLFast (P : String → Bool) (x : List InitStep) : Bool := (InitStep.namesGlobalLF P [] x).1
@[csimp] theorem InitStep.namesGlobalL_eq_fast : @InitStep.namesGlobalL = @InitStep.namesGlobalLFast := by
  funext P x; exact (InitStep.namesGlobalLF P [] x).2.symm
/-- `Init.namesGlobal`, as the compiled code computes it. -/
def Init.namesGlobalFast (P : String → Bool) (x : Init) : Bool := (Init.namesGlobalF P [] x).1
@[csimp] theorem Init.namesGlobal_eq_fast : @Init.namesGlobal = @Init.namesGlobalFast := by
  funext P x; exact (Init.namesGlobalF P [] x).2.symm
/-- `InitItem.namesGlobalL`, as the compiled code computes it. -/
def InitItem.namesGlobalLFast (P : String → Bool) (x : List InitItem) : Bool := (InitItem.namesGlobalLF P [] x).1
@[csimp] theorem InitItem.namesGlobalL_eq_fast : @InitItem.namesGlobalL = @InitItem.namesGlobalLFast := by
  funext P x; exact (InitItem.namesGlobalLF P [] x).2.symm
/-- `Stmt.namesGlobal`, as the compiled code computes it. -/
def Stmt.namesGlobalFast (P : String → Bool) (x : Stmt) : Bool := (Stmt.namesGlobalF P [] x).1
@[csimp] theorem Stmt.namesGlobal_eq_fast : @Stmt.namesGlobal = @Stmt.namesGlobalFast := by
  funext P x; exact (Stmt.namesGlobalF P [] x).2.symm
/-- `Stmt.namesGlobalL`, as the compiled code computes it. -/
def Stmt.namesGlobalLFast (P : String → Bool) (x : List Stmt) : Bool := (Stmt.namesGlobalLF P [] x).1
@[csimp] theorem Stmt.namesGlobalL_eq_fast : @Stmt.namesGlobalL = @Stmt.namesGlobalLFast := by
  funext P x; exact (Stmt.namesGlobalLF P [] x).2.symm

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
partial def unfoldE (e : Expr) : Expr := unfoldER [] e

/-- `unfoldE`, in the lowering of an atomic compound assignment whose
operands as written give the images made of them (`ru`, `Reuse`, #658). -/
partial def unfoldER (ru : Reuse) (e : Expr) : Expr :=
  match ru.find? e with
  | some e' => e'
  | none =>
  match e with
  | .mk (.folded _ v) .. => unfoldER ru v
  | .mk n t c l sp => .mk (unfoldN ru n) t c l sp

partial def unfoldN (ru : Reuse) : ExprNode → ExprNode
  | .paren e ls => .paren (unfoldER ru e) ls
  | .sizeofExpr o v => .sizeofExpr (unfoldER ru o) (unfoldER ru v)
  | .offsetof t ds xs v => .offsetof t ds (xs.map (unfoldER ru)) (unfoldER ru v)
  | .typesCompatible a b ab bb v =>
    .typesCompatible a b (ab.map fun (n, x) => (n, unfoldER ru x)) (bb.map fun (n, x) => (n, unfoldER ru x)) (unfoldER ru v)
  | .alignofExpr o v => .alignofExpr (unfoldER ru o) (unfoldER ru v)
  | .unevaluatedBounds bs x => .unevaluatedBounds (bs.map fun (n, y) => (n, unfoldER ru y)) (unfoldER ru x)
  | .folded w v => .folded w (unfoldER ru v)
  | .foldedArgs as x => .foldedArgs (as.map (unfoldER ru)) (unfoldER ru x)
  | .extension x => .extension (unfoldER ru x)
  | .plus x => .plus (unfoldER ru x)
  | .calleeWrappers ws x => .calleeWrappers ws (unfoldER ru x)
  | .staticCompoundLit x => .staticCompoundLit (unfoldER ru x)
  | .realImag i x => .realImag i (unfoldER ru x)
  | .generic c x ts os i => .generic (unfoldER ru c) (unfoldER ru x) ts (os.map (unfoldER ru)) i
  | .builtinCall n as un l => .builtinCall n (as.map (unfoldER ru)) (un.map (unfoldER ru))
    (match l with
      | .atomic a => .atomic (a.map (unfoldER ru))
      | l => l)
  -- (The operands, then the lowering, which holds them again: each once.)
  | .atomicCompound o l r a =>
    let l' := unfoldER ru l
    let r' := r.map (unfoldER ru)
    .atomicCompound o l' r' (a.map (unfoldER (.ofCompound l l' r r')))
  | .atomicOp a => .atomicOp (a.map (unfoldER ru))
  | .vlaSizeofExpr o sz ev => .vlaSizeofExpr (unfoldER ru o) (unfoldER ru sz) ev
  | n@(.var _) | n@(.stringLit _) | n@(.intConst _) | n@(.enumConst ..) | n@(.floatConst _) | n@(.complexConst ..)
  | n@(.sizeofType ..) | n@(.alignofType ..) | n@(.labelAddr ..) => n
  | .conv k e c fa rp => .conv k (unfoldER ru e) c fa rp
  | .vlaSizeof t e => .vlaSizeof t (unfoldER ru e)
  | .unary op k e => .unary op k (unfoldER ru e)
  | .logNot e => .logNot (unfoldER ru e)
  | .arith op k a b fa => .arith op k (unfoldER ru a) (unfoldER ru b) fa
  | .cmp op k a b fa => .cmp op k (unfoldER ru a) (unfoldER ru b) fa
  | .ptrAdd p i sz sub => .ptrAdd (unfoldER ru p) (unfoldER ru i) sz sub
  | .ptrDiff a b sz => .ptrDiff (unfoldER ru a) (unfoldER ru b) sz
  | .vmPtrAdd p i sz sub => .vmPtrAdd (unfoldER ru p) (unfoldER ru i) (unfoldER ru sz) sub
  | .vmPtrDiff a b sz => .vmPtrDiff (unfoldER ru a) (unfoldER ru b) (unfoldER ru sz)
  | .logAnd a b => .logAnd (unfoldER ru a) (unfoldER ru b)
  | .logOr a b => .logOr (unfoldER ru a) (unfoldER ru b)
  | .cond c a b => .cond (unfoldER ru c) (unfoldER ru a) (unfoldER ru b)
  | .comma a b => .comma (unfoldER ru a) (unfoldER ru b)
  | .deref e sb => .deref (unfoldER ru e) sb
  | .addrOf e => .addrOf (unfoldER ru e)
  | .member e c i => .member (unfoldER ru e) c i
  | .bitField e c i => .bitField (unfoldER ru e) c i
  | .complexPart im e => .complexPart im (unfoldER ru e)
  | .assign a b => .assign (unfoldER ru a) (unfoldER ru b)
  | .compoundAssign op k a b ct ck bk fa => .compoundAssign op k (unfoldER ru a) (unfoldER ru b) ct ck bk fa
  | .ptrCompoundAssign a i sz sub => .ptrCompoundAssign (unfoldER ru a) (unfoldER ru i) sz sub
  | .intPtrAddAssign a p sz fc => .intPtrAddAssign (unfoldER ru a) (unfoldER ru p) sz fc
  | .incDec pre inc e k ct fa => .incDec pre inc (unfoldER ru e) k ct fa
  | .ptrIncDec pre inc e sz => .ptrIncDec pre inc (unfoldER ru e) sz
  | .vmPtrCompoundAssign a i sz sub => .vmPtrCompoundAssign (unfoldER ru a) (unfoldER ru i) (unfoldER ru sz) sub
  | .vmPtrIncDec pre inc e sz => .vmPtrIncDec pre inc (unfoldER ru e) (unfoldER ru sz)
  | .vlaBoundExpr b x r => .vlaBoundExpr b (unfoldER ru x) (unfoldER ru r)
  | .call fn args ft g => .call (unfoldER ru fn) (args.map (unfoldER ru)) ft g
  | .builtin b args n fa => .builtin b (args.map (unfoldER ru)) n fa
  | .vaArg e => .vaArg (unfoldER ru e)
  | .compoundLit n init d => .compoundLit n (unfoldInit init) d
  | .stmtExpr sc body v => .stmtExpr sc (body.map unfoldS) (v.map (unfoldER ru))
  | .stmtExprValue e d after => .stmtExprValue (unfoldER ru e) d (after.map unfoldS)
  | .vaListCopy e d => .vaListCopy (unfoldER ru e) d
  | .vmTypeName pre x => .vmTypeName (pre.map unfoldS) (unfoldER ru x)
  | .atomicLoad o m bf => .atomicLoad (unfoldER ru o) m bf
  | .atomicStore o v m bf => .atomicStore (unfoldER ru o) (unfoldER ru v) m bf
  | .atomicExchange o v m bf => .atomicExchange (unfoldER ru o) (unfoldER ru v) m bf
  | .atomicRMW op o v old m => .atomicRMW op (unfoldER ru o) (unfoldER ru v) old m
  | .atomicCompareExchange o e d w s fl bf wb =>
    .atomicCompareExchange (unfoldER ru o) (unfoldER ru e) (unfoldER ru d) w s fl bf wb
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
