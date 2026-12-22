/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.TypedSource.Basic
import LeanCFrontend.Ast.RenameBounds

/-!
# The temporaries lowering names

Typing records where a function needs a temporary object and what it
holds, and gives each an id (`TempId`), which the tree has where the AST
has the temporary's name: the hidden bounds of variable length arrays
(their declarations, the `vlaBound` statements that set them, the reads of
them, and every type that has one), the value of a statement expression
whose body allocates variable length arrays (`ExprNode.stmtExprValue`), the
copy of a `va_list` value (`ExprNode.vaListCopy`), the value of a GNU range
designator (`Init.rangeValue`) and the temporaries of an atomic operation
(`AtomicLowering`). Lowering makes the temporaries with their ids
(`FunctionDecl.toAst`: the two values' statements and objects too), and
then names them (`nameTemps`): in the function's AST, each id becomes the
temporary's name (`TempId.name?`), wherever it is.

A function without a temporary is left as it is (`Stmt.anyDecl`, on the
tree). In one with temporaries, the bounds are renamed in the types
through a memo of the types' nodes (`RenameBoundsMemo`), threaded through
the program's functions, so that a type met in many places is renamed once
and the renamed types share what the AST's share, and a type without a
bound is itself. The memo is filled first (`preE`), and then read by the
renaming (`renE`), which rebuilds each node of the function's AST, just
made and not shared, in place. An initialiser's value that has nothing to
rename (`changesE`) is kept: the stores of a GNU range share their value
(`Resolved.entriesSteps`), which would otherwise be copied for each.

In a program with a hidden bound, the static initialisers' types are
renamed too (`nameStaticTemps`): a folded initialiser of a `static` object
declared in a function can keep a type with one.
-/

namespace LeanCFrontend.TypedSource

open LeanCFrontend.Ast (QualType FunType CType LocalVar VarRef AtomicRMWOp)
open LeanCFrontend.Ast.RenameBoundsMemo (Cache addQ addF lookupQ lookupF hasBoundQ hasBoundF)

/-- The renaming of the ids of temporaries (`TempId.name?`). -/
abbrev tempσ : String → Option String := TempId.name?

/-! The declarations lowering lists (`Locals.collect`, visited in the same
places): a function has a temporary only if one of them is one (each
temporary is declared, a hidden bound by its `vlaBound` statement or, a
bound of a parameter's type name, by a `declare`), and a type has a hidden
bound only if one of them is a bound. -/

mutual

def Expr.anyDecl (p : LocalDecl → Bool) : Expr → Bool
  | .mk n _ _ _ _ => ExprNode.anyDecl p n
termination_by e => sizeOf e

def ExprNode.anyDecl (p : LocalDecl → Bool) : ExprNode → Bool
  | .paren e _ | .sizeofExpr _ e | .offsetof _ _ _ e | .typesCompatible _ _ _ _ e | .generic _ e _ _ _
  | .alignofExpr _ e | .unevaluatedBounds _ e | .folded _ e | .foldedArgs _ e
  | .extension e | .plus e | .calleeWrappers _ e | .staticCompoundLit e | .realImag _ e
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e
  | .member e _ _ | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e
  | .atomicLoad e _ _ =>
    Expr.anyDecl p e
  | .vlaSizeofExpr x sz ev => (ev && Expr.anyDecl p x) || Expr.anyDecl p sz
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _
  | .logAnd a b | .logOr a b | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _
  | .ptrCompoundAssign a b _ _ | .intPtrAddAssign a b _ _ | .atomicStore a b _ _ | .atomicExchange a b _ _
  | .atomicRMW _ a b _ _ | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
    Expr.anyDecl p a || Expr.anyDecl p b
  | .cond a b d | .atomicCompareExchange a b d _ _ _ _ _ | .vmPtrAdd a b d _ | .vmPtrDiff a b d
  | .vmPtrCompoundAssign a b d _ =>
    Expr.anyDecl p a || Expr.anyDecl p b || Expr.anyDecl p d
  | .builtinCall _ args _ l =>
    match l with
    | .arg _ | .sequencedArg _ none | .libCall .. => args.attach.any fun ⟨x, _⟩ => Expr.anyDecl p x
    | .sequencedArg _ (some d) => p d || args.attach.any fun ⟨x, _⟩ => Expr.anyDecl p x
    | .atomic a => AtomicLowering.anyDecl p a
    | _ => false
  | .atomicCompound _ _ _ a | .atomicOp a => AtomicLowering.anyDecl p a
  | .var _ | .intConst _ | .enumConst .. | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .labelAddr .. | .atomicFence _ | .atomicSignalFence _ => false
  | .call f args _ _ => Expr.anyDecl p f || args.attach.any fun ⟨x, _⟩ => Expr.anyDecl p x
  | .builtin _ args _ _ => args.attach.any fun ⟨x, _⟩ => Expr.anyDecl p x
  | .compoundLit _ init d => d.any p || Init.anyDecl p init
  | .stmtExprValue e d after =>
    p d || Expr.anyDecl p e || after.attach.any fun ⟨s, _⟩ => Stmt.anyDecl p s
  | .vaListCopy e d => p d || Expr.anyDecl p e
  | .vmTypeName pre x => (pre.attach.any fun ⟨s, _⟩ => Stmt.anyDecl p s) || Expr.anyDecl p x
  | .stmtExpr _ body v =>
    (body.attach.any fun ⟨x, _⟩ => Stmt.anyDecl p x) ||
      match v with
      | some v => Expr.anyDecl p v
      | none => false
termination_by n => sizeOf n

def AtomicLowering.anyDecl (p : LocalDecl → Bool) : AtomicLowering → Bool
  | .native e => Expr.anyDecl p e
  | .libCall _ args => args.attach.any fun ⟨x, _⟩ => Expr.anyDecl p x
  | .load _ x _ o t => p t || Expr.anyDecl p x || AtomicOrder.anyDecl p o
  | .store _ x v _ o t _ => p t || Expr.anyDecl p x || Expr.anyDecl p v || AtomicOrder.anyDecl p o
  | .exchange _ x v _ o t1 t2 =>
    p t1 || p t2 || Expr.anyDecl p x || Expr.anyDecl p v || AtomicOrder.anyDecl p o
  | .compareExchange _ x e d _ so fo t =>
    p t || Expr.anyDecl p x || Expr.anyDecl p e || Expr.anyDecl p d || AtomicOrder.anyDecl p so ||
      AtomicOrder.anyDecl p fo
  | .rmwLoop _ _ _ obj v _ o _ _ ot pt vt t1 t2 =>
    ot.any p || pt.any p || vt.any p || p t1 || p t2 || Expr.anyDecl p obj || Expr.anyDecl p v ||
      AtomicOrder.anyDecl p o
  | .syncCas obj old new _ t lib =>
    p t || (match lib with
      | some (_, _, t2) => p t2
      | none => false) || Expr.anyDecl p obj || Expr.anyDecl p old || Expr.anyDecl p new
  | .syncValLoop _ _ x d _ dt v eq =>
    dt.any p || p v || Expr.anyDecl p x || Expr.anyDecl p d || Expr.anyDecl p eq
  | .unseq ops inner =>
    (ops.attach.any fun ⟨⟨x, t⟩, h⟩ =>
      have : sizeOf x < sizeOf ops := by
        have := Array.sizeOf_lt_of_mem h; simp only [Prod.mk.sizeOf_spec] at this; omega
      Expr.anyDecl p x || t.any p) || AtomicLowering.anyDecl p inner
  | .withPre pre inner => Expr.anyDecl p pre || AtomicLowering.anyDecl p inner
termination_by a => sizeOf a

def AtomicOrder.anyDecl (p : LocalDecl → Bool) : AtomicOrder → Bool
  | .const _ => false
  | .runtime e => Expr.anyDecl p e
termination_by o => sizeOf o

def InitStep.anyDecl (p : LocalDecl → Bool) : InitStep → Bool
  | .store _ v => Expr.anyDecl p v
  | _ => false
termination_by s => sizeOf s

def Init.anyDecl (p : LocalDecl → Bool) : Init → Bool
  | .none | .empty .. | .string .. => false
  | .expr e _ | .scalar e _ _ _ => Expr.anyDecl p e
  | .rangeValue t e _ => p t || Expr.anyDecl p e
  | .steps ss => ss.attach.any fun ⟨x, _⟩ => InitStep.anyDecl p x
  | .list items _ _ => items.attach.any fun ⟨x, _⟩ => InitItem.anyDecl p x
  | .compound _ _ _ i => Init.anyDecl p i
termination_by i => sizeOf i

def InitItem.anyDecl (p : LocalDecl → Bool) : InitItem → Bool
  | .mk _ _ x o _ _ => o == .live && Init.anyDecl p x
termination_by e => sizeOf e

def Stmt.anyDecl (p : LocalDecl → Bool) : Stmt → Bool
  | .expr e | .computedGoto e | .vlaAlloc _ e _ | .typeofOperand _ e => Expr.anyDecl p e
  | .declare d => p d
  | .init _ steps => steps.attach.any fun ⟨x, _⟩ => InitStep.anyDecl p x
  | .initObject _ _ init => Init.anyDecl p init
  | .block _ body | .seq body => body.attach.any fun ⟨x, _⟩ => Stmt.anyDecl p x
  | .ite e a (some b) => Expr.anyDecl p e || Stmt.anyDecl p a || Stmt.anyDecl p b
  | .ite e a none => Expr.anyDecl p e || Stmt.anyDecl p a
  | .while e s | .switch e s | .doWhile s e => Expr.anyDecl p e || Stmt.anyDecl p s
  | .for e st s _ =>
    (match e with
      | some e => Expr.anyDecl p e
      | none => false) ||
    (match st with
      | some e => Expr.anyDecl p e
      | none => false) || Stmt.anyDecl p s
  | .case _ _ s | .default s | .label _ s => Stmt.anyDecl p s
  | .ret e =>
    match e with
    | some e => Expr.anyDecl p e
    | none => false
  | .vlaBound _ e d => d.any p || Expr.anyDecl p e
  | .goto _ | .break | .continue | .null | .vmStatic .. | .typedef .. | .pragma _ | .vlaObject .. => false
  | .asm _ outs ins =>
    (outs.attach.any fun ⟨x, _⟩ => Expr.anyDecl p x) || ins.attach.any fun ⟨x, _⟩ => Expr.anyDecl p x
termination_by s => sizeOf s

end

namespace Temps

/-- What the naming of a function's temporaries reads: the memo of its
types, the names of its temporaries by id (so that each is one string),
and whether it has a hidden bound, without which no type has one to
rename. -/
structure Ren where
  cache : Cache tempσ
  names : Std.HashMap String String
  bounds : Bool

/-! The first step fills the memo with the function's types. Each returns
the record it was given, updated, which is not shared while it is (taken
apart first). -/

@[inline] def Ren.addType (p : Ren) (x : QualType) : Ren :=
  if !p.bounds || Ast.TypeMemo.isLeaf x.ty then p else
  match p with
  | ⟨c, ns, b⟩ => ⟨addQ c x, ns, b⟩

@[inline] def Ren.addFn (p : Ren) (f : FunType) : Ren :=
  if !p.bounds then p else
  match p with
  | ⟨c, ns, b⟩ => ⟨addF c f, ns, b⟩

def Ren.addRmwOp (p : Ren) : AtomicRMWOp → Ren
  | .arith _ _ ct _ _ _ | .nand _ ct _ _ => p.addType ct
  | _ => p

/-! The second step reads it. -/

/-- A name, or the name of the temporary whose id it is. -/
@[inline] def Ren.name (R : Ren) (s : String) : String :=
  if s.front != '%' then s else
  match R.names[s]? with
  | some n => n
  | none => (TempId.name? s).getD s

@[inline] def Ren.qt (R : Ren) (x : QualType) : QualType := if !R.bounds then x else (lookupQ R.cache x).1

@[inline] def Ren.fn (R : Ren) (f : FunType) : FunType := if !R.bounds then f else (lookupF R.cache f).1

def Ren.localVar (R : Ren) (v : LocalVar) : LocalVar := { v with name := R.name v.name, type := R.qt v.type }

def Ren.rmwOp (R : Ren) : AtomicRMWOp → AtomicRMWOp
  | .arith op k ct tc fc fa => .arith op k (R.qt ct) tc fc fa
  | .nand k ct tc fc => .nand k (R.qt ct) tc fc
  | op => op

mutual

/-- `p` with the types in `e`. -/
def preE (p : Ren) : Ast.Expr → Ren
  | .mk n t _ _ => preN (p.addType t) n
termination_by e => sizeOf e

def preN (p : Ren) : Ast.ExprNode → Ren
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .labelAddr .. | .atomicFence _
  | .atomicSignalFence _ => p
  | .sizeofType t _ _ | .alignofType t _ _ => p.addType t
  | .vlaSizeof t e => preE (p.addType t) e
  | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _ | .bitField e _ _
  | .complexPart _ e | .ptrIncDec _ _ e _ | .vaArg e | .atomicLoad e _ _ => preE p e
  | .vlaBoundExpr _ a b | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _
  | .logAnd a b | .logOr a b | .comma a b | .assign a b | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ | .vmPtrIncDec _ _ a b | .atomicStore a b _ _ | .atomicExchange a b _ _ =>
    preE (preE p a) b
  | .vmPtrAdd a b d _ | .vmPtrDiff a b d | .cond a b d | .vmPtrCompoundAssign a b d _
  | .atomicCompareExchange a b d _ _ _ _ _ => preE (preE (preE p a) b) d
  | .compoundAssign _ _ a b ct _ _ _ => preE (preE (p.addType ct) a) b
  | .incDec _ _ a _ ct _ => preE (p.addType ct) a
  | .call f as ft _ => as.attach.foldl (fun p ⟨x, _⟩ => preE p x) (preE (p.addFn ft) f)
  | .builtin _ as _ _ => as.attach.foldl (fun p ⟨x, _⟩ => preE p x) p
  | .compoundLit _ steps => steps.attach.foldl (fun p ⟨x, _⟩ => preI p x) p
  | .stmtExpr _ body v =>
    let p := body.attach.foldl (fun p ⟨x, _⟩ => preS p x) p
    match v with
    | some v => preE p v
    | none => p
  | .atomicRMW op a b _ _ => preE (preE (p.addRmwOp op) a) b
termination_by n => sizeOf n

def preI (p : Ren) : Ast.InitStep → Ren
  | .store _ v => preE p v
  | _ => p
termination_by s => sizeOf s

def preS (p : Ren) : Ast.Stmt → Ren
  | .expr e | .computedGoto e | .vlaBound _ e | .vlaAlloc _ e _ => preE p e
  | .init _ steps => steps.attach.foldl (fun p ⟨x, _⟩ => preI p x) p
  | .block _ body => body.attach.foldl (fun p ⟨x, _⟩ => preS p x) p
  | .ite c a b => preS (preS (preE p c) a) b
  | .while c s | .switch c s | .doWhile s c => preS (preE p c) s
  | .for c st s _ =>
    let p := match c with
      | some c => preE p c
      | none => p
    let p := match st with
      | some e => preE p e
      | none => p
    preS p s
  | .case _ _ s | .default s | .label _ s | .vlaExit _ s => preS p s
  | .ret e =>
    match e with
    | some e => preE p e
    | none => p
  | .vmStatic _ t => p.addType t
  | .goto _ | .break | .continue | .null | .vlaFree _ | .vmDecl _ | .pragma _ => p
  | .asm _ outs ins => ins.attach.foldl (fun p ⟨x, _⟩ => preE p x) (outs.attach.foldl (fun p ⟨x, _⟩ => preE p x) p)
termination_by s => sizeOf s

end

/-- Whether the name `s` is an id that the naming replaces. -/
@[inline] def Ren.renames (s : String) : Bool := s.front == '%'

/-- Whether the type `x` changes (`Ren.qt`). -/
@[inline] def Ren.qtChanges (R : Ren) (x : QualType) : Bool := R.bounds && (hasBoundQ R.cache x).1

mutual

/-- Whether `renE R e` may differ from `e`: whether `e` has a name or a
type to rename (or a statement expression, not looked into). `e` is
renamed only if so, so that an expression that the AST shares (the value
of a GNU range, in each of its stores, `Resolved.entriesSteps`) and that
has nothing to rename is not copied for each of its uses. -/
def changesE (R : Ren) : Ast.Expr → Bool
  | .mk n t _ _ => R.qtChanges t || changesN R n
termination_by e => sizeOf e

def changesN (R : Ren) : Ast.ExprNode → Bool
  | .var (.local n) => Ren.renames n
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .labelAddr .. | .atomicFence _
  | .atomicSignalFence _ => false
  | .sizeofType t _ _ | .alignofType t _ _ => R.qtChanges t
  | .vlaSizeof t e => R.qtChanges t || changesE R e
  | .vlaBoundExpr b x y => Ren.renames b || changesE R x || changesE R y
  | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _ | .bitField e _ _
  | .complexPart _ e | .ptrIncDec _ _ e _ | .vaArg e | .atomicLoad e _ _ => changesE R e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _
  | .logAnd a b | .logOr a b | .comma a b | .assign a b | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ | .vmPtrIncDec _ _ a b | .atomicStore a b _ _ | .atomicExchange a b _ _ =>
    changesE R a || changesE R b
  | .vmPtrAdd a b d _ | .vmPtrDiff a b d | .cond a b d | .vmPtrCompoundAssign a b d _
  | .atomicCompareExchange a b d _ _ _ _ _ => changesE R a || changesE R b || changesE R d
  | .compoundAssign _ _ a b ct _ _ _ => R.qtChanges ct || changesE R a || changesE R b
  | .incDec _ _ a _ ct _ => R.qtChanges ct || changesE R a
  | .call f as ft _ =>
    (R.bounds && (hasBoundF R.cache ft).1) || changesE R f || as.attach.any fun ⟨x, _⟩ => changesE R x
  | .builtin _ as _ _ => as.attach.any fun ⟨x, _⟩ => changesE R x
  | .compoundLit n steps =>
    Ren.renames n || steps.attach.any fun ⟨x, _⟩ => changesI R x
  | .stmtExpr .. => true
  | .atomicRMW op a b _ _ =>
    (match op with
      | .arith _ _ ct _ _ _ | .nand _ ct _ _ => R.qtChanges ct
      | _ => false) || changesE R a || changesE R b
termination_by n => sizeOf n

def changesI (R : Ren) : Ast.InitStep → Bool
  | .store _ v => changesE R v
  | _ => false
termination_by s => sizeOf s

end

mutual

/-- `e` with its temporaries named, from the memo of `R`. -/
def renE (R : Ren) : Ast.Expr → Ast.Expr
  | .mk n t c l => .mk (renN R n) (R.qt t) c l
termination_by e => sizeOf e

def renN (R : Ren) : Ast.ExprNode → Ast.ExprNode
  | .var (.local n) => .var (.local (R.name n))
  | .var v => .var v
  | .intConst v => .intConst v
  | .floatConst v => .floatConst v
  | .complexConst re im => .complexConst re im
  | .stringLit s => .stringLit s
  | .sizeofType t v m => .sizeofType (R.qt t) v m
  | .alignofType t v m => .alignofType (R.qt t) v m
  | .vlaSizeof t sz => .vlaSizeof (R.qt t) (renE R sz)
  | .vlaBoundExpr b sz rest => .vlaBoundExpr (R.name b) (renE R sz) (renE R rest)
  | .conv k x fc fe rp => .conv k (renE R x) fc fe rp
  | .unary op k x => .unary op k (renE R x)
  | .logNot x => .logNot (renE R x)
  | .arith op k a b fe => .arith op k (renE R a) (renE R b) fe
  | .cmp op k a b fe => .cmp op k (renE R a) (renE R b) fe
  | .ptrAdd a b sz sub => .ptrAdd (renE R a) (renE R b) sz sub
  | .ptrDiff a b sz => .ptrDiff (renE R a) (renE R b) sz
  | .vmPtrAdd a b sz sub => .vmPtrAdd (renE R a) (renE R b) (renE R sz) sub
  | .vmPtrDiff a b sz => .vmPtrDiff (renE R a) (renE R b) (renE R sz)
  | .logAnd a b => .logAnd (renE R a) (renE R b)
  | .logOr a b => .logOr (renE R a) (renE R b)
  | .cond c a b => .cond (renE R c) (renE R a) (renE R b)
  | .comma a b => .comma (renE R a) (renE R b)
  | .deref x sub => .deref (renE R x) sub
  | .addrOf x => .addrOf (renE R x)
  | .labelAddr f l => .labelAddr f l
  | .member x c i => .member (renE R x) c i
  | .bitField x c i => .bitField (renE R x) c i
  | .complexPart im x => .complexPart im (renE R x)
  | .assign a b => .assign (renE R a) (renE R b)
  | .compoundAssign op k a b ct toC fromC fe =>
    .compoundAssign op k (renE R a) (renE R b) (R.qt ct) toC fromC fe
  | .ptrCompoundAssign a b sz sub => .ptrCompoundAssign (renE R a) (renE R b) sz sub
  | .intPtrAddAssign a b sz fromC => .intPtrAddAssign (renE R a) (renE R b) sz fromC
  | .incDec pre inc x k ct fe => .incDec pre inc (renE R x) k (R.qt ct) fe
  | .ptrIncDec pre inc x sz => .ptrIncDec pre inc (renE R x) sz
  | .vmPtrCompoundAssign a b sz sub => .vmPtrCompoundAssign (renE R a) (renE R b) (renE R sz) sub
  | .vmPtrIncDec pre inc a sz => .vmPtrIncDec pre inc (renE R a) (renE R sz)
  | .call f args ft g => .call (renE R f) (args.attach.map fun ⟨x, _⟩ => renE R x) (R.fn ft) g
  | .builtin b args name fe => .builtin b (args.attach.map fun ⟨x, _⟩ => renE R x) name fe
  | .vaArg x => .vaArg (renE R x)
  | .compoundLit n steps => .compoundLit (R.name n) (steps.attach.map fun ⟨x, _⟩ => renI R x)
  | .stmtExpr locals body v =>
    let v := match v with
      | some v => some (renE R v)
      | none => none
    .stmtExpr (locals.map R.name) (body.attach.map fun ⟨x, _⟩ => renS R x) v
  | .atomicLoad x o buf => .atomicLoad (renE R x) o buf
  | .atomicStore x v o buf => .atomicStore (renE R x) (renE R v) o buf
  | .atomicExchange x v o buf => .atomicExchange (renE R x) (renE R v) o buf
  | .atomicRMW op x v old o => .atomicRMW (R.rmwOp op) (renE R x) (renE R v) old o
  | .atomicCompareExchange x e d weak s f buf wb =>
    .atomicCompareExchange (renE R x) (renE R e) (renE R d) weak s f buf wb
  | .atomicFence o => .atomicFence o
  | .atomicSignalFence o => .atomicSignalFence o
termination_by n => sizeOf n

def renI (R : Ren) : Ast.InitStep → Ast.InitStep
  | .store path v => if changesE R v then .store path (renE R v) else .store path v
  | .zero path => .zero path
  | .string path units count => .string path units count
termination_by s => sizeOf s

def renS (R : Ren) : Ast.Stmt → Ast.Stmt
  | .expr e => .expr (renE R e)
  | .init n steps => .init (R.name n) (steps.attach.map fun ⟨x, _⟩ => renI R x)
  | .block locals body => .block (locals.map R.name) (body.attach.map fun ⟨x, _⟩ => renS R x)
  | .ite c a b => .ite (renE R c) (renS R a) (renS R b)
  | .while c s => .while (renE R c) (renS R s)
  | .doWhile s c => .doWhile (renS R s) (renE R c)
  | .for c step s init =>
    let c := match c with
      | some c => some (renE R c)
      | none => none
    let step := match step with
      | some e => some (renE R e)
      | none => none
    let init := match init with
      | .decl xs => .decl (xs.map R.name)
      | i => i
    .for c step (renS R s) init
  | .switch e s => .switch (renE R e) (renS R s)
  | .case lo hi s => .case lo hi (renS R s)
  | .default s => .default (renS R s)
  | .label n s => .label n (renS R s)
  | .goto n => .goto n
  | .computedGoto e => .computedGoto (renE R e)
  | .break => .break
  | .continue => .continue
  | .ret e =>
    match e with
    | some e => .ret (some (renE R e))
    | none => .ret none
  | .null => .null
  | .vlaBound b e => .vlaBound (R.name b) (renE R e)
  | .vlaAlloc x e al => .vlaAlloc (R.name x) (renE R e) al
  | .vlaFree names => .vlaFree (names.map R.name)
  | .vlaExit names j => .vlaExit (names.map R.name) (renS R j)
  | .vmDecl x => .vmDecl (R.name x)
  | .vmStatic x t => .vmStatic x (R.qt t)
  | .asm info outs ins => .asm info (outs.attach.map fun ⟨x, _⟩ => renE R x) (ins.attach.map fun ⟨x, _⟩ => renE R x)
  | .pragma d => .pragma d
termination_by s => sizeOf s

end

/-- The parameter `p` with its temporaries named (the bound of its outermost
length). -/
def Ren.param (R : Ren) (p : Ast.Param) : Ast.Param :=
  let ob := match p.outerBound with
    | some { len := .variable n, static } => some { len := .variable (R.name n), static }
    | ob => ob
  { p with var := R.localVar p.var, incoming := R.qt p.incoming, outerBound := ob }

end Temps

open Temps

namespace Temps

/-- `p` with the types in the static initialiser `i`. -/
def preSI (p : Ren) : Ast.StaticInit → Ren
  | .scalar e => preE p e
  | .array es | .struct es => es.attach.foldl (fun p ⟨x, _⟩ => preSI p x) p
  | .union _ i => preSI p i
  | .string _ | .zero => p
termination_by i => sizeOf i

/-- The static initialiser `i` with its temporaries named, from the memo
of `R`. -/
def renSI (R : Ren) : Ast.StaticInit → Ast.StaticInit
  | .scalar e => if changesE R e then .scalar (renE R e) else .scalar e
  | .array es => .array (es.attach.map fun ⟨x, _⟩ => renSI R x)
  | .struct es => .struct (es.attach.map fun ⟨x, _⟩ => renSI R x)
  | .union k i => .union k (renSI R i)
  | i => i
termination_by i => sizeOf i

end Temps

/-- The object `g` with the hidden bounds in the types of its initialiser
named, through the memo `c`, and the memo with its types. A static
object declared in a function with a hidden bound can have one, in a type
that its folded initialiser keeps (`static _Bool q = 1 ? 0 : p;` with `p`
a pointer to a variable length array). -/
def nameStaticTemps (c : Cache tempσ) (g : Ast.GlobalVar) : Ast.GlobalVar × Cache tempσ :=
  match g.init with
  | none => (g, c)
  | some gi =>
    let R := preSI ⟨c, {}, true⟩ gi.typed
    ({ g with init := some { gi with typed := renSI R gi.typed } }, R.cache)

/-- The AST `a` of the function `f` with the temporaries it made named
(`TempId.name?`), through the memo `c` of the types renamed, the memo
with the function's types, and whether the function has a hidden bound.
`a` is `f`'s AST, made with the ids (`FunctionDecl.toAst`), and is renamed
in place. A function without a temporary is itself; in one without a
hidden bound, no type changes. -/
def nameTemps (c : Cache tempσ) (f : FunctionDecl) (a : Ast.FunctionDecl) :
    Ast.FunctionDecl × Cache tempσ × Bool :=
  match f.body with
  | none => (a, c, false)
  | some fb =>
    -- (A function with a hidden bound has one early, before the
    -- declaration that has its type.)
    let bounds := fb.body.anyDecl fun d => TempId.kind? d.var.name == some .vlaBound
    if !bounds && !fb.body.anyDecl (fun d => (TempId.kind? d.var.name).isSome) then (a, c, false) else
    match a with
    | { body := some ⟨params, locals, knr, body⟩, type, .. } =>
      let names := locals.foldl (fun ns v =>
        if v.name.front != '%' then ns else
        match TempId.name? v.name with
        | some n => ns.insert v.name n
        | none => ns) {}
      let p : Ren := ⟨c, names, bounds⟩
      let p := params.foldl (fun p q => (p.addType q.var.type).addType q.incoming) p
      let p := locals.foldl (fun p v => p.addType v.type) (preS (p.addFn type) body)
      let R := p
      ({ a with type := R.fn type, body := some ⟨params.map R.param, locals.map R.localVar, knr, renS R body⟩ },
        R.cache, bounds)
    | _ => (a, c, bounds)

end LeanCFrontend.TypedSource
