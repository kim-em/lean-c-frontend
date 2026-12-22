/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.TypedSource.Basic

/-!
# Lowering of atomic operations

The expansions lowering makes of the atomic operations typing resolved
(`TypedSource.AtomicLowering`): the calls of the generic `libatomic`
functions with their temporaries, the compare-exchange loops of the
read-modify-writes of objects that are not lock-free, and the evaluation
of unsequenced operands (`docs/AST.md`, *Atomic operations*). Each takes
the operands already lowered, and the type and position of the node
holding the operation, and builds the AST.
-/

namespace LeanCFrontend.TypedSource.LowerAtomic

open LeanCFrontend.Ast (QualType FunType ValueCat VarRef ConvKind ArithKind MemOrder AtomicRMWOp CType)

/-- An order operand, lowered: a constant, or the expression computing it. -/
abbrev Order := Sum MemOrder Ast.Expr

def intTy (k : IntKind) : QualType := .ofType (.int k)
def voidTy : QualType := .ofType .void
def voidPtrTy : QualType := .ofType (.pointer voidTy)

def intC (v : Int) (k : IntKind) (loc : SrcPos) : Ast.Expr := .mk (.intConst v) (intTy k) .rvalue loc

/-- The conversion `k` of `e` to `t`, at `e`'s position. -/
def conv (k : ConvKind) (e : Ast.Expr) (t : QualType) : Ast.Expr := .mk (.conv k e false false []) t .rvalue e.loc

/-- `conv k e t`, unless `e` has the type `t`. -/
def convTo (k : ConvKind) (e : Ast.Expr) (t : CType) : Ast.Expr :=
  if e.ty.ty.same t then e else conv k e (.ofType t)

/-- The plain read of an lvalue of non-atomic type. -/
def readLvalue (x : Ast.Expr) : Ast.Expr :=
  .mk (.conv .lvalue x false false []) (x.ty.unqual.withWritten x.ty.written) .rvalue x.loc

/-- The temporary `n` of type `t`, an lvalue. -/
def var (n : String) (t : QualType) (loc : SrcPos) : Ast.Expr := .mk (.var (.local n)) t .lvalue loc

/-- `(void *)&x`. -/
def voidAddr (x : Ast.Expr) : Ast.Expr :=
  conv .pointerToPointer (.mk (.addrOf x) (.ofType (.pointer x.ty)) .rvalue x.loc) voidPtrTy

/-- `(void *)p`. -/
def voidPtr (p : Ast.Expr) : Ast.Expr :=
  if p.ty.ty.same (.pointer (.ofType .void)) then p else conv .pointerToPointer p voidPtrTy

/-- The pointer to an object operand `*p`. -/
def objPointer (obj : Ast.Expr) : Ast.Expr :=
  match obj.node with
  | .deref q _ => q
  | _ => .mk (.addrOf obj) (.ofType (.pointer obj.ty)) .rvalue obj.loc

/-- A memory order as a `libatomic` argument. -/
def orderArg (o : MemOrder) (loc : SrcPos) : Ast.Expr :=
  intC (match o with
    | .relaxed => 0 | .consume => 1 | .acquire => 2 | .release => 3 | .acqRel => 4 | .seqCst => 5) .int loc

def orderExpr (o : Order) (loc : SrcPos) : Ast.Expr :=
  match o with
  | .inl o => orderArg o loc
  | .inr e => e

def sizeArg (tg : Target) (n : Nat) (loc : SrcPos) : Ast.Expr := intC n tg.sizeT loc

/-- The arithmetic of the integer type `k`. -/
def intArith (tg : Target) (k : IntKind) : ArithKind :=
  if tg.isSigned k then .signed (tg.intWidth k) else .unsigned (tg.intWidth k)

/-- The comparison kind of an arithmetic kind. -/
def cmpKindOf : ArithKind → Ast.CmpKind
  | .signed w => .signed w
  | .unsigned w => .unsigned w
  | .float => .float
  | .double => .double
  | .longDouble => .longDouble
  | .complexFloat => .complexFloat
  | .complexDouble => .complexDouble

/-- A call, with the arguments `args`, of the external function `fn`
(declared with the type `declared`, with the prototype `called`), at
`loc`: through a pointer to `called` when `declared` has no prototype. Its
type is the return type of the function type it is called through;
`generated` is the call's flag (`Ast.ExprNode.call`). -/
def libCallAst (fn : VarRef) (declared called : FunType) (generated : Bool) (args : Array Ast.Expr) (ty : QualType)
    (cat : ValueCat) (loc : SrcPos) : Ast.Expr :=
  let fty : QualType := .ofType (.function declared)
  let fe : Ast.Expr := .mk (.conv .functionDecay (.mk (.var fn) fty .lvalue loc) false false [])
    (.ofType (.pointer fty)) .rvalue loc
  let fe := if declared.prototyped then fe else
    .mk (.conv .pointerToPointer fe true false []) (.ofType (.pointer (.ofType (.function called)))) .rvalue loc
  .mk (.call fe args (if declared.prototyped then declared else called) generated) ty cat loc

/-- The call of a generic `libatomic` function. -/
def call (f : LibFn) (args : Array Ast.Expr) (loc : SrcPos) : Ast.Expr :=
  let ft := if f.declared.prototyped then f.declared else f.called
  libCallAst f.fn f.declared f.called f.generated args ft.ret .rvalue loc

/-- The compound literal `name` initialised with `v`. -/
def valueLit (name : String) (v : Ast.Expr) (loc : SrcPos) : Ast.Expr :=
  .mk (.compoundLit name #[.store #[] v]) v.ty .lvalue loc

/-- `(__atomic_load (size, p, &tmp, order), tmp)`, of type `vt`. -/
def load (tg : Target) (fn : LibFn) (p : Ast.Expr) (size : Nat) (o : Order) (tmp : String)
    (vt : QualType) (loc : SrcPos) : Ast.Expr :=
  let t := var tmp vt loc
  let c := call fn #[sizeArg tg size loc, voidPtr p, voidAddr t, orderExpr o loc] loc
  .mk (.comma c (readLvalue t)) vt .rvalue loc

/-- `__atomic_store (size, p, &(T){v}, order)`, and, when `value`, the
literal's value after it (of type `ty`). -/
def store (tg : Target) (fn : LibFn) (p v : Ast.Expr) (size : Nat) (o : Order) (val : String) (value : Bool)
    (ty : QualType) (loc : SrcPos) : Ast.Expr :=
  let c := call fn #[sizeArg tg size loc, voidPtr p, voidAddr (valueLit val v loc), orderExpr o loc] loc
  if value then .mk (.comma c (readLvalue (var val v.ty loc))) ty .rvalue loc else c

/-- `(__atomic_exchange (size, p, &(T){v}, &tmp, order), tmp)`, of type `vt`. -/
def exchange (tg : Target) (fn : LibFn) (p v : Ast.Expr) (size : Nat) (o : Order) (val tmp : String)
    (vt : QualType) (loc : SrcPos) : Ast.Expr :=
  let lit := valueLit val v loc
  let t := var tmp vt loc
  let c := call fn #[sizeArg tg size loc, voidPtr p, voidAddr lit, voidAddr t, orderExpr o loc] loc
  .mk (.comma c (readLvalue t)) vt .rvalue loc

/-- `__atomic_compare_exchange (size, p, e, &(T){d}, success, failure)`. -/
def compareExchange (tg : Target) (fn : LibFn) (p e d : Ast.Expr) (size : Nat) (s f : Order) (val : String)
    (loc : SrcPos) : Ast.Expr :=
  call fn #[sizeArg tg size loc, voidPtr p, voidPtr e, voidAddr (valueLit val d loc), orderExpr s loc,
    orderExpr f loc] loc

/-- The update of a read-modify-write on the temporary `new` (of the
object's value type) with the operand `v` (`Elab.rmwUpdate`). -/
def rmwUpdate (tg : Target) (op : AtomicRMWOp) (new v : Ast.Expr) (byElements : Bool) (loc : SrcPos) :
    Ast.Expr :=
  let vt := new.ty
  match op with
  | .arith a k ct toC fromC fe => .mk (.compoundAssign a k new v ct toC fromC fe) vt .rvalue loc
  | .nand k ct toC fromC =>
    let x := convTo toC (readLvalue new) ct.ty
    let andE : Ast.Expr := .mk (.arith .bitAnd k x v false) ct .rvalue loc
    let notE : Ast.Expr := .mk (.unary .bitNot k andE) ct .rvalue loc
    .mk (.assign new (convTo fromC notE vt.ty)) vt .rvalue loc
  | .ptrAdd sz sub true =>
    let ut := intTy tg.sizeT
    let k := intArith tg tg.sizeT
    let x := conv .pointerToInt (readLvalue new) ut
    let d := convTo .assign v (.int tg.sizeT)
    let d := if sz == 1 then d else .mk (.arith .mul k d (intC sz tg.sizeT loc) false) ut .rvalue loc
    let r : Ast.Expr := .mk (.arith (if sub then .sub else .add) k x d false) ut .rvalue loc
    .mk (.assign new (conv .intToPointer r vt)) vt .rvalue loc
  | .ptrAdd sz sub false =>
    if byElements then .mk (.ptrCompoundAssign new v sz sub) vt .rvalue loc else
    let cp : QualType := .ofType (.pointer (intTy .char))
    let x := conv .pointerToPointer (readLvalue new) cp
    let y := conv .pointerToPointer (.mk (.ptrAdd x v 1 sub) cp .rvalue loc) vt
    .mk (.assign new y) vt .rvalue loc
  | .intPtrAdd sz fromC => .mk (.intPtrAddAssign new v sz fromC) vt .rvalue loc

/-- A read-modify-write of an object that is not lock-free, as a
compare-exchange loop (`AtomicLowering.rmwLoop`, `Elab.casLoop`). -/
def rmwLoop (tg : Target) (lf cf : LibFn) (op : AtomicRMWOp) (obj v : Ast.Expr) (fetchOld : Bool) (o : Order)
    (size : Nat) (byElements : Bool) (orderTmp ptrTmp valTmp : Option String) (oldN newN : String)
    (loc : SrcPos) : Ast.Expr :=
  let vt := obj.ty.valueType
  let n := sizeArg tg size loc
  let intT := intTy .int
  let (setOrd, so, fo) : Option Ast.Expr × Ast.Expr × Ast.Expr := match o with
    | .inl o =>
      let fo : MemOrder := match o with
        | .release => .relaxed
        | .acqRel => .acquire
        | o => o
      (none, orderArg o loc, orderArg fo loc)
    | .inr e =>
      let ot := var (orderTmp.getD "") intT loc
      let set : Ast.Expr := .mk (.assign ot e) intT .rvalue loc
      let k := intArith tg .int
      let eq (x : Int) : Ast.Expr :=
        .mk (.cmp .eq (cmpKindOf k) (readLvalue ot) (intC x .int loc) false) intT .rvalue loc
      let fo : Ast.Expr := .mk (.cond (eq 3) (intC 0 .int loc)
        (.mk (.cond (eq 4) (intC 2 .int loc) (readLvalue ot)) intT .rvalue loc)) intT .rvalue loc
      (some set, readLvalue ot, fo)
  let pt : QualType := .ofType (.pointer obj.ty)
  let (addr0, addr) := match ptrTmp with
    | none => (voidAddr obj, voidAddr obj)
    | some t =>
      let ptmp := var t pt loc
      let set : Ast.Expr := .mk (.assign ptmp (.mk (.addrOf obj) pt .rvalue loc)) pt .rvalue loc
      (voidPtr set, voidPtr (readLvalue ptmp))
  let (setVal, val) : Option Ast.Expr × Ast.Expr := match valTmp with
    | none => (none, v)
    | some t =>
      let vtmp := var t v.ty.unqual loc
      (some (.mk (.assign vtmp v) v.ty.unqual .rvalue loc), readLvalue vtmp)
  let ord0 := [setVal, setOrd].foldr (init := fo) fun x acc => match x with
    | some x => .mk (.comma (conv .toVoid x voidTy) acc) intT .rvalue loc
    | none => acc
  let old := var oldN vt loc
  let new := var newN vt loc
  let ld := call lf #[n, addr0, voidAddr old, ord0] loc
  let upd := rmwUpdate tg op new val byElements loc
  let copy : Ast.Expr := .mk (.assign new (readLvalue old)) vt .rvalue loc
  let cas := call cf #[n, addr, voidAddr old, voidAddr new, so, fo] loc
  let cond : Ast.Expr := .mk (.logNot cas) intT .rvalue loc
  let body : Array Ast.Stmt := #[.expr ld, .doWhile (.block #[] #[.expr copy, .expr upd]) cond]
  .mk (.stmtExpr #[] body (some (readLvalue (if fetchOld then old else new)))) vt .rvalue loc

/-- `__sync_bool_compare_and_swap` and `__sync_val_compare_and_swap`
(`AtomicLowering.syncCas`). -/
def syncCas (tg : Target) (obj old new : Ast.Expr) (wb : Bool) (val : String)
    (lib : Option (LibFn × Nat × String)) (loc : SrcPos) : Ast.Expr :=
  let vt := obj.ty.valueType
  let lit := valueLit val old loc
  let cas : Ast.Expr := match lib with
    | none => .mk (.atomicCompareExchange obj lit new false .seqCst .seqCst false wb) (intTy .bool) .rvalue loc
    | some (fn, size, val2) =>
      compareExchange tg fn (objPointer obj) (.mk (.addrOf lit) (.ofType (.pointer vt)) .rvalue loc) new size
        (.inl .seqCst) (.inl .seqCst) val2 loc
  if wb then .mk (.comma cas (readLvalue (var val old.ty loc))) vt .rvalue loc else cas

/-- `__sync_val_compare_and_swap` on an object that is not lock-free
(`AtomicLowering.syncValLoop`, `Elab.syncValCasLoop`), of type `vt`. -/
def syncValLoop (tg : Target) (lf cf : LibFn) (p d : Ast.Expr) (size : Nat) (dTmp : Option String)
    (vN : String) (eq : Ast.Expr) (vt : QualType) (loc : SrcPos) : Ast.Expr :=
  let intT := intTy .int
  let n := sizeArg tg size loc
  let addr := voidPtr p
  let (setD, dd) : Array Ast.Stmt × Ast.Expr := match dTmp with
    | some t =>
      let x := var t vt loc
      (#[.expr (.mk (.assign x d) vt .rvalue loc)], x)
    | none => (#[], match d.node with
      | .conv .lvalue x _ _ _ => x
      | _ => d)
  let v := var vN vt loc
  let seqCst := orderArg .seqCst loc
  let ld := call lf #[n, addr, voidAddr v, seqCst] loc
  let cas := call cf #[n, addr, voidAddr v, voidAddr dd, seqCst, seqCst] loc
  let cond : Ast.Expr := .mk (.logAnd eq (.mk (.logNot cas) intT .rvalue loc)) intT .rvalue loc
  let body := setD ++ #[.expr ld, .while cond .null]
  .mk (.stmtExpr #[] body (some (readLvalue v))) vt .rvalue loc

/-- The evaluation of the unsequenced operands `ops` (each lowered, with
its temporary, if it has one), before `inner`: `(void)(L1 + ... + Ln),
inner` (`AtomicLowering.unseq`, `Elab.bindUnseq`). -/
def unseq (tg : Target) (ops : Array (Ast.Expr × Option String)) (inner : Ast.Expr) (loc : SrcPos) :
    Ast.Expr :=
  let intT := intTy .int
  let zero := intC 0 .int loc
  let leaves := ops.map fun (e, t?) => match t? with
    | some t =>
      let set : Ast.Expr := .mk (.assign (var t e.ty.unqual loc) e) e.ty.unqual .rvalue loc
      (.mk (.comma (conv .toVoid set voidTy) zero) intT .rvalue loc : Ast.Expr)
    | none => .mk (.comma (conv .toVoid e voidTy) zero) intT .rvalue loc
  let ordered := if tg.arch == "aarch64" then leaves else leaves.reverse
  let k := intArith tg .int
  let sum := ordered.foldl (init := none) fun acc l => match acc with
    | none => some l
    | some a => some (.mk (.arith .add k a l false) intT .rvalue loc)
  .mk (.comma (conv .toVoid (sum.getD zero) voidTy) inner) inner.ty .rvalue inner.loc

end LeanCFrontend.TypedSource.LowerAtomic
