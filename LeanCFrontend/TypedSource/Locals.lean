/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.TypedSource.Basic

/-!
# The declarations of a typed function body

The automatic objects of a function are the declarations in its typed body
(`LocalDecl`): the `declare` statements and the declarations the nodes that
make objects hold (compound literals, hidden bounds, temporaries). Lowering
builds the AST's lists from them (`TypedSource.lower`): the function's
`locals` has every declaration, and the list of each block and statement
expression the declarations in its scope, each in the order typing made the
objects (`LocalDecl.index`).

The traversal sees what lowering lowers, and only that: not the operands
that lowering drops (the operand of `sizeof`, a generic selection's
controlling expression and other associations, the arguments of a builtin
call that lowers to a constant, the written operands of an atomic compound
assignment, which its operation holds again). An object that typing made in
a dropped operand is declared by a `declare` statement of its scope
(`Elab.closeScope`). The functions are structural, so that a proof can
unfold them.
-/

namespace LeanCFrontend.TypedSource

/-- The hidden bounds of a variably modified type (`Elab.vmBounds`): those
of a statement expression's value are read after it, and are objects of
the enclosing scope. -/
def typeBounds : Ast.CType → List String
  | .array (.mk e _ _) (.variable b) => b :: typeBounds e
  | .array (.mk e _ _) _ => typeBounds e
  | .pointer (.mk q _ _) => typeBounds q
  | .function (.mk (.mk r _ _) _ _ _) => typeBounds r
  | .atomic b _ _ => typeBounds b
  | _ => []

/-- `acc` with the declaration `d`, which a scope's list has when it is in
a block's (`deep`: the function's, which has every one). -/
@[inline] def addDecl (deep : Bool) (acc : Array LocalDecl) (d : LocalDecl) : Array LocalDecl :=
  if deep || d.inBlock then acc.push d else acc

/-- `acc` with the declaration `d`, if any. -/
@[inline] def addDeclO (deep : Bool) (acc : Array LocalDecl) : Option LocalDecl → Array LocalDecl
  | some d => addDecl deep acc d
  | none => acc

mutual

/-- `acc` with the declarations in `e` (`deep`: all of them; otherwise those
of the scope `e` is in, not in a block or statement expression inside it,
but for the hidden bounds of such a statement expression's value, which are
the enclosing scope's). -/
def Expr.decls (deep : Bool) (acc : Array LocalDecl) : Expr → Array LocalDecl
  | .mk n ty _ _ _ => ExprNode.decls deep ty.ty acc n

/-- `Expr.decls` of a node of type `ty`. -/
def ExprNode.decls (deep : Bool) (ty : Ast.CType) (acc : Array LocalDecl) : ExprNode → Array LocalDecl
  | .paren e _ | .sizeofExpr _ e | .offsetof _ _ _ e | .typesCompatible _ _ _ _ e | .generic _ e _ _ _
  | .builtinCall _ _ _ (.expansion e) => Expr.decls deep acc e
  | .builtinCall _ _ _ (.atomic a) | .atomicCompound _ _ _ a | .atomicOp a => AtomicLowering.decls deep acc a
  | .builtinCall _ ⟨args⟩ _ l =>
    match l with
    | .arg _ | .libCall .. => Expr.declsL deep acc args
    | _ => acc
  | .vlaSizeofExpr x sz ev => Expr.decls deep (if ev then Expr.decls deep acc x else acc) sz
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .labelAddr .. | .atomicFence _ | .atomicSignalFence _ => acc
  | .vlaSizeof _ e | .conv _ e _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e | .atomicLoad e _ _ =>
    Expr.decls deep acc e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
    Expr.decls deep (Expr.decls deep acc a) b
  | .cond a b c | .atomicCompareExchange a b c _ _ _ _ _ | .vmPtrAdd a b c _ | .vmPtrDiff a b c
  | .vmPtrCompoundAssign a b c _ =>
    Expr.decls deep (Expr.decls deep (Expr.decls deep acc a) b) c
  | .call f ⟨args⟩ _ _ => Expr.declsL deep (Expr.decls deep acc f) args
  | .builtin _ ⟨args⟩ _ _ => Expr.declsL deep acc args
  | .compoundLit _ init d => Init.decls deep (addDeclO deep acc d) init
  | .vmTypeName ⟨pre⟩ x => Expr.decls deep (Stmt.declsL deep acc pre) x
  | .stmtExpr ⟨body⟩ v =>
    if deep then Expr.declsO deep (Stmt.declsL deep acc body) v else
    match typeBounds ty with
    | [] => acc
    | keep =>
      (Expr.declsO false (Stmt.declsL false #[] body) v).foldl (init := acc) fun acc d =>
        if keep.contains d.name then acc.push d else acc

def AtomicLowering.decls (deep : Bool) (acc : Array LocalDecl) : AtomicLowering → Array LocalDecl
  | .native e => Expr.decls deep acc e
  | .libCall _ ⟨args⟩ => Expr.declsL deep acc args
  | .load _ p _ o t => AtomicOrder.decls deep (Expr.decls deep (addDecl deep acc t) p) o
  | .store _ p v _ o t _ =>
    AtomicOrder.decls deep (Expr.decls deep (Expr.decls deep (addDecl deep acc t) p) v) o
  | .exchange _ p v _ o t1 t2 =>
    AtomicOrder.decls deep (Expr.decls deep (Expr.decls deep (addDecl deep (addDecl deep acc t1) t2) p) v) o
  | .compareExchange _ p e d _ so fo t =>
    AtomicOrder.decls deep (AtomicOrder.decls deep
      (Expr.decls deep (Expr.decls deep (Expr.decls deep (addDecl deep acc t) p) e) d) so) fo
  | .rmwLoop _ _ _ obj v _ o _ _ ot pt vt t1 t2 =>
    let acc := addDecl deep (addDecl deep (addDeclO deep (addDeclO deep (addDeclO deep acc ot) pt) vt) t1) t2
    AtomicOrder.decls deep (Expr.decls deep (Expr.decls deep acc obj) v) o
  | .syncCas obj old new _ t lib =>
    let acc := addDecl deep acc t
    let acc := match lib with
      | some (_, _, t2) => addDecl deep acc t2
      | none => acc
    Expr.decls deep (Expr.decls deep (Expr.decls deep acc obj) old) new
  | .syncValLoop _ _ p d _ dt v eq =>
    Expr.decls deep (Expr.decls deep (Expr.decls deep (addDecl deep (addDeclO deep acc dt) v) p) d) eq
  | .unseq ⟨ops⟩ inner => AtomicLowering.decls deep (AtomicLowering.declsOps deep acc ops) inner
  | .withPre pre inner => AtomicLowering.decls deep (Expr.decls deep acc pre) inner

def AtomicLowering.declsOps (deep : Bool) (acc : Array LocalDecl) : List (Expr × Option LocalDecl) → Array LocalDecl
  | [] => acc
  | (e, t) :: ops => AtomicLowering.declsOps deep (addDeclO deep (Expr.decls deep acc e) t) ops

def AtomicOrder.decls (deep : Bool) (acc : Array LocalDecl) : AtomicOrder → Array LocalDecl
  | .const _ => acc
  | .runtime e => Expr.decls deep acc e

def Expr.declsO (deep : Bool) (acc : Array LocalDecl) : Option Expr → Array LocalDecl
  | none => acc
  | some e => Expr.decls deep acc e

def Expr.declsL (deep : Bool) (acc : Array LocalDecl) : List Expr → Array LocalDecl
  | [] => acc
  | e :: es => Expr.declsL deep (Expr.decls deep acc e) es

def InitStep.declsL (deep : Bool) (acc : Array LocalDecl) : List InitStep → Array LocalDecl
  | [] => acc
  | .store _ v :: ss => InitStep.declsL deep (Expr.decls deep acc v) ss
  | _ :: ss => InitStep.declsL deep acc ss

def Init.decls (deep : Bool) (acc : Array LocalDecl) : Init → Array LocalDecl
  | .none | .empty _ | .string .. => acc
  | .expr e _ => Expr.decls deep acc e
  | .rangeValue t e _ => Expr.decls deep (addDecl deep acc t) e
  | .steps ⟨ss⟩ => InitStep.declsL deep acc ss
  | .array ⟨es⟩ => InitEntry.declsL deep acc es
  | .struct ⟨ms⟩ => Init.declsL deep acc ms
  | .union _ x => Init.decls deep acc x

def InitEntry.declsL (deep : Bool) (acc : Array LocalDecl) : List InitEntry → Array LocalDecl
  | [] => acc
  | .mk _ _ x :: es => InitEntry.declsL deep (Init.decls deep acc x) es

def Init.declsL (deep : Bool) (acc : Array LocalDecl) : List Init → Array LocalDecl
  | [] => acc
  | x :: xs => Init.declsL deep (Init.decls deep acc x) xs

/-- `acc` with the declarations in `s` (`Expr.decls`). -/
def Stmt.decls (deep : Bool) (acc : Array LocalDecl) : Stmt → Array LocalDecl
  | .expr e => Expr.decls deep acc e
  | .declare d => addDecl deep acc d
  | .init _ ⟨steps⟩ => InitStep.declsL deep acc steps
  | .initObject _ _ init ⟨temps⟩ => Init.decls deep (temps.foldl (addDecl deep) acc) init
  | .block ⟨body⟩ => if deep then Stmt.declsL deep acc body else acc
  | .seq ⟨body⟩ => Stmt.declsL deep acc body
  | .ite c a b => Stmt.decls deep (Stmt.decls deep (Expr.decls deep acc c) a) b
  | .while c s | .switch c s => Stmt.decls deep (Expr.decls deep acc c) s
  | .doWhile s c => Expr.decls deep (Stmt.decls deep acc s) c
  | .for c st s _ => Stmt.decls deep (Expr.declsO deep (Expr.declsO deep acc c) st) s
  | .case _ _ s | .default s | .label _ s | .vlaExit _ s => Stmt.decls deep acc s
  | .ret e => Expr.declsO deep acc e
  | .computedGoto e | .vlaAlloc _ e _ | .typeofOperand _ e => Expr.decls deep acc e
  | .vlaBound _ e d => Expr.decls deep (addDeclO deep acc d) e
  | .goto _ | .break | .continue | .null | .vlaFree _ | .vmDecl _ | .vmStatic .. | .typedef .. | .pragma _
  | .vlaObject .. => acc
  | .asm _ ⟨outs⟩ ⟨ins⟩ => Expr.declsL deep (Expr.declsL deep acc outs) ins

def Stmt.declsL (deep : Bool) (acc : Array LocalDecl) : List Stmt → Array LocalDecl
  | [] => acc
  | s :: ss => Stmt.declsL deep (Stmt.decls deep acc s) ss

end

/-- Declarations in the order typing made their objects (`LocalDecl.index`). -/
def sortDecls (ds : Array LocalDecl) : Array LocalDecl :=
  if ds.size ≤ 1 then ds else (ds.toList.mergeSort fun a b => a.index ≤ b.index).toArray

/-- The names of the objects of a block whose statements are `body`, in
order (`Ast.Stmt.block`). -/
def blockLocals (body : Array Stmt) : Array String :=
  (sortDecls (Stmt.declsL false #[] body.toList)).map (·.name)

/-- The names of the objects of a statement expression of type `ty` with
the statements `body` and the value `v`, in order (`Ast.ExprNode.stmtExpr`):
its scope's, but the hidden bounds of `ty`. -/
def stmtExprLocals (ty : Ast.CType) (body : Array Stmt) (v : Option Expr) : Array String :=
  let ds := Expr.declsO false (Stmt.declsL false #[] body.toList) v
  let keep := typeBounds ty
  let ds := if keep.isEmpty then ds else ds.filter fun d => !keep.contains d.name
  (sortDecls ds).map (·.name)

/-- Every declaration of a function body, in order
(`Ast.FunctionBody.locals`). -/
def bodyDecls (body : Stmt) : Array LocalDecl :=
  sortDecls (Stmt.decls true #[] body)

end LeanCFrontend.TypedSource
