/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Ast.Program

/-!
# Erasing enumerated types (issue #374)

`Program.eraseEnums p` is `p` with every complete enumerated type
`.enum id` replaced by its compatible integer type `.int k`, `k` being the
enum table's `compatible` (C11 6.7.2.2p4; a C23 fixed underlying type is
the compatible type too), wherever a type occurs in the program: nested in
pointer, array, function and atomic types; in the member types of the
composite table; in the types of objects, functions, parameters and
locals; in the type of every expression node and the types nodes carry
(the operand of `sizeof` and `_Alignof`, a function call's function type,
the computation type of a compound assignment, an increment or an atomic
read-modify-write, a `vmStatic` declaration's type); in static
initialisers; and in the typedef table. An incomplete enumerated type (a
GNU forward declaration `enum E;` never completed) stays as it is. Nothing
else changes: the enum table itself, names, values, positions.

So an enumeration constant (an `intConst` node) keeps its value, and its
type becomes the type it has in C: `int` (C17 6.7.2.2p3), which it has
already, or, where the frontend gives it the enumerated type (a C23 fixed
underlying type, or GNU values outside `int`, as GCC 13 and later type
them: `EnumInfo.constantsHaveEnumType`), the compatible type.

It is meant for consumers whose semantics of types has no enum table: it
runs on an elaborated program, after every compatibility check, so the
types it identifies (an enumerated type and its compatible type) have
already done their work. `LeanCFrontend.Check.EraseEnums` proves that it
keeps the program well typed and keeps the size and alignment of every
type.

Every function here is plain structural recursion, with the lists of the
nodes' arrays (`⟨args⟩`) recursed through by companion list functions.
-/

namespace LeanCFrontend.Ast

/-- The compatible integer type of enumerated type `id` of the enum table
`es`, if that type is complete. -/
def enumCompat? (es : Array EnumInfo) (id : EnumId) : Option IntKind :=
  match es[id]? with
  | some e => if e.complete then some e.compatible else none
  | none => none

mutual
/-- `ty` with each complete enumerated type replaced by its compatible
integer type (`enumCompat?`), at any depth. -/
def CType.eraseEnums (es : Array EnumInfo) : CType → CType
  | .enum id =>
    match enumCompat? es id with
    | some k => .int k
    | none => .enum id
  | .pointer q => .pointer (QualType.eraseEnums es q)
  | .array q n => .array (QualType.eraseEnums es q) n
  | .function f => .function (FunType.eraseEnums es f)
  | .atomic b sz al => .atomic (CType.eraseEnums es b) sz al
  | .void => .void
  | .int k => .int k
  | .float k => .float k
  | .complex k => .complex k
  | .composite id => .composite id
  | .nullptr => .nullptr
def QualType.eraseEnums (es : Array EnumInfo) : QualType → QualType
  | .mk t q w => .mk (CType.eraseEnums es t) q w
def FunType.eraseEnums (es : Array EnumInfo) : FunType → FunType
  | .mk r ps v p => .mk (QualType.eraseEnums es r) (QualType.eraseEnumsList es ps) v p
def QualType.eraseEnumsList (es : Array EnumInfo) : List QualType → List QualType
  | [] => []
  | q :: qs => QualType.eraseEnums es q :: QualType.eraseEnumsList es qs
end

/-- The operation of an atomic read-modify-write, with its computation
type erased. -/
def AtomicRMWOp.eraseEnums (es : Array EnumInfo) : AtomicRMWOp → AtomicRMWOp
  | .arith op k ct toC fromC fe => .arith op k (ct.eraseEnums es) toC fromC fe
  | .nand k ct toC fromC => .nand k (ct.eraseEnums es) toC fromC
  | .ptrAdd sz sub addr => .ptrAdd sz sub addr
  | .intPtrAdd sz fromC => .intPtrAdd sz fromC

mutual
def Expr.eraseEnums (es : Array EnumInfo) : Expr → Expr
  | .mk n T cat loc => .mk (ExprNode.eraseEnums es n) (T.eraseEnums es) cat loc
def ExprNode.eraseEnums (es : Array EnumInfo) : ExprNode → ExprNode
  | .var v => .var v
  | .intConst v => .intConst v
  | .floatConst v => .floatConst v
  | .complexConst re im => .complexConst re im
  | .stringLit s => .stringLit s
  | .sizeofType A v => .sizeofType (A.eraseEnums es) v
  | .alignofType A v => .alignofType (A.eraseEnums es) v
  | .vlaSizeof A sz => .vlaSizeof (A.eraseEnums es) (Expr.eraseEnums es sz)
  | .vlaBoundExpr b sz rest => .vlaBoundExpr b (Expr.eraseEnums es sz) (Expr.eraseEnums es rest)
  | .conv k x fc fe => .conv k (Expr.eraseEnums es x) fc fe
  | .unary op k x => .unary op k (Expr.eraseEnums es x)
  | .logNot x => .logNot (Expr.eraseEnums es x)
  | .arith op k a b fe => .arith op k (Expr.eraseEnums es a) (Expr.eraseEnums es b) fe
  | .cmp op k a b fe => .cmp op k (Expr.eraseEnums es a) (Expr.eraseEnums es b) fe
  | .ptrAdd a b sz sub => .ptrAdd (Expr.eraseEnums es a) (Expr.eraseEnums es b) sz sub
  | .ptrDiff a b sz => .ptrDiff (Expr.eraseEnums es a) (Expr.eraseEnums es b) sz
  | .vmPtrAdd a b sz sub =>
    .vmPtrAdd (Expr.eraseEnums es a) (Expr.eraseEnums es b) (Expr.eraseEnums es sz) sub
  | .vmPtrDiff a b sz => .vmPtrDiff (Expr.eraseEnums es a) (Expr.eraseEnums es b) (Expr.eraseEnums es sz)
  | .logAnd a b => .logAnd (Expr.eraseEnums es a) (Expr.eraseEnums es b)
  | .logOr a b => .logOr (Expr.eraseEnums es a) (Expr.eraseEnums es b)
  | .cond c a b => .cond (Expr.eraseEnums es c) (Expr.eraseEnums es a) (Expr.eraseEnums es b)
  | .comma a b => .comma (Expr.eraseEnums es a) (Expr.eraseEnums es b)
  | .deref x sub => .deref (Expr.eraseEnums es x) sub
  | .addrOf x => .addrOf (Expr.eraseEnums es x)
  | .labelAddr f l => .labelAddr f l
  | .member x c i => .member (Expr.eraseEnums es x) c i
  | .bitField x c i => .bitField (Expr.eraseEnums es x) c i
  | .complexPart im x => .complexPart im (Expr.eraseEnums es x)
  | .assign a b => .assign (Expr.eraseEnums es a) (Expr.eraseEnums es b)
  | .compoundAssign op k a b ct toC fromC fe =>
    .compoundAssign op k (Expr.eraseEnums es a) (Expr.eraseEnums es b) (ct.eraseEnums es) toC fromC fe
  | .ptrCompoundAssign a b sz sub => .ptrCompoundAssign (Expr.eraseEnums es a) (Expr.eraseEnums es b) sz sub
  | .intPtrAddAssign a b sz fromC => .intPtrAddAssign (Expr.eraseEnums es a) (Expr.eraseEnums es b) sz fromC
  | .incDec pre inc x k ct fe => .incDec pre inc (Expr.eraseEnums es x) k (ct.eraseEnums es) fe
  | .ptrIncDec pre inc x sz => .ptrIncDec pre inc (Expr.eraseEnums es x) sz
  | .vmPtrCompoundAssign a b sz sub =>
    .vmPtrCompoundAssign (Expr.eraseEnums es a) (Expr.eraseEnums es b) (Expr.eraseEnums es sz) sub
  | .vmPtrIncDec pre inc a sz => .vmPtrIncDec pre inc (Expr.eraseEnums es a) (Expr.eraseEnums es sz)
  | .call f ⟨args⟩ ft g => .call (Expr.eraseEnums es f) ⟨Expr.eraseEnumsList es args⟩ (ft.eraseEnums es) g
  | .builtin b ⟨args⟩ name fe => .builtin b ⟨Expr.eraseEnumsList es args⟩ name fe
  | .vaArg x => .vaArg (Expr.eraseEnums es x)
  | .compoundLit n ⟨steps⟩ => .compoundLit n ⟨InitStep.eraseEnumsList es steps⟩
  | .stmtExpr locals ⟨body⟩ v => .stmtExpr locals ⟨Stmt.eraseEnumsList es body⟩ (Expr.eraseEnumsO es v)
  | .atomicLoad x o buf => .atomicLoad (Expr.eraseEnums es x) o buf
  | .atomicStore x v o buf => .atomicStore (Expr.eraseEnums es x) (Expr.eraseEnums es v) o buf
  | .atomicExchange x v o buf => .atomicExchange (Expr.eraseEnums es x) (Expr.eraseEnums es v) o buf
  | .atomicRMW op x v old o =>
    .atomicRMW (op.eraseEnums es) (Expr.eraseEnums es x) (Expr.eraseEnums es v) old o
  | .atomicCompareExchange x e d weak s f buf wb =>
    .atomicCompareExchange (Expr.eraseEnums es x) (Expr.eraseEnums es e) (Expr.eraseEnums es d)
      weak s f buf wb
  | .atomicFence o => .atomicFence o
  | .atomicSignalFence o => .atomicSignalFence o
def Expr.eraseEnumsO (es : Array EnumInfo) : Option Expr → Option Expr
  | none => none
  | some e => some (Expr.eraseEnums es e)
def Expr.eraseEnumsList (es : Array EnumInfo) : List Expr → List Expr
  | [] => []
  | e :: rest => Expr.eraseEnums es e :: Expr.eraseEnumsList es rest
def InitStep.eraseEnums (es : Array EnumInfo) : InitStep → InitStep
  | .store path v => .store path (Expr.eraseEnums es v)
  | .zero path => .zero path
  | .string path units count => .string path units count
def InitStep.eraseEnumsList (es : Array EnumInfo) : List InitStep → List InitStep
  | [] => []
  | s :: rest => InitStep.eraseEnums es s :: InitStep.eraseEnumsList es rest
def Stmt.eraseEnums (es : Array EnumInfo) : Stmt → Stmt
  | .expr e => .expr (Expr.eraseEnums es e)
  | .init n ⟨steps⟩ => .init n ⟨InitStep.eraseEnumsList es steps⟩
  | .block locals ⟨body⟩ => .block locals ⟨Stmt.eraseEnumsList es body⟩
  | .ite c a b => .ite (Expr.eraseEnums es c) (Stmt.eraseEnums es a) (Stmt.eraseEnums es b)
  | .while c s => .while (Expr.eraseEnums es c) (Stmt.eraseEnums es s)
  | .doWhile s c => .doWhile (Stmt.eraseEnums es s) (Expr.eraseEnums es c)
  | .for c step s init => .for (Expr.eraseEnumsO es c) (Expr.eraseEnumsO es step) (Stmt.eraseEnums es s) init
  | .switch e s => .switch (Expr.eraseEnums es e) (Stmt.eraseEnums es s)
  | .case lo hi s => .case lo hi (Stmt.eraseEnums es s)
  | .default s => .default (Stmt.eraseEnums es s)
  | .label n s => .label n (Stmt.eraseEnums es s)
  | .goto n => .goto n
  | .computedGoto e => .computedGoto (Expr.eraseEnums es e)
  | .break => .break
  | .continue => .continue
  | .ret e => .ret (Expr.eraseEnumsO es e)
  | .null => .null
  | .vlaBound b e => .vlaBound b (Expr.eraseEnums es e)
  | .vlaAlloc x e al => .vlaAlloc x (Expr.eraseEnums es e) al
  | .vlaFree names => .vlaFree names
  | .vlaExit names j => .vlaExit names (Stmt.eraseEnums es j)
  | .vmDecl x => .vmDecl x
  | .vmStatic x T => .vmStatic x (T.eraseEnums es)
  | .asm info ⟨outs⟩ ⟨ins⟩ => .asm info ⟨Expr.eraseEnumsList es outs⟩ ⟨Expr.eraseEnumsList es ins⟩
  | .pragma d => .pragma d
def Stmt.eraseEnumsList (es : Array EnumInfo) : List Stmt → List Stmt
  | [] => []
  | s :: rest => Stmt.eraseEnums es s :: Stmt.eraseEnumsList es rest
end

mutual
/-- A static initialiser, its scalar expressions erased. -/
def StaticInit.eraseEnums (es : Array EnumInfo) : StaticInit → StaticInit
  | .scalar e => .scalar (e.eraseEnums es)
  | .array ⟨xs⟩ => .array ⟨StaticInit.eraseEnumsList es xs⟩
  | .string units => .string units
  | .struct ⟨xs⟩ => .struct ⟨StaticInit.eraseEnumsList es xs⟩
  | .union i x => .union i (StaticInit.eraseEnums es x)
  | .zero => .zero
def StaticInit.eraseEnumsList (es : Array EnumInfo) : List StaticInit → List StaticInit
  | [] => []
  | x :: xs => StaticInit.eraseEnums es x :: StaticInit.eraseEnumsList es xs
end

def Member.eraseEnums (es : Array EnumInfo) (m : Member) : Member :=
  { m with type := m.type.eraseEnums es }

def Composite.eraseEnums (es : Array EnumInfo) (c : Composite) : Composite :=
  { c with members := c.members.map (Member.eraseEnums es) }

def LocalVar.eraseEnums (es : Array EnumInfo) (v : LocalVar) : LocalVar :=
  { v with type := v.type.eraseEnums es }

def GlobalInit.eraseEnums (es : Array EnumInfo) (gi : GlobalInit) : GlobalInit :=
  { gi with typed := gi.typed.eraseEnums es }

def GlobalVar.eraseEnums (es : Array EnumInfo) (g : GlobalVar) : GlobalVar :=
  { g with type := g.type.eraseEnums es, init := g.init.map (GlobalInit.eraseEnums es) }

def Param.eraseEnums (es : Array EnumInfo) (pa : Param) : Param :=
  { pa with var := pa.var.eraseEnums es, incoming := pa.incoming.eraseEnums es }

def FunctionBody.eraseEnums (es : Array EnumInfo) (b : FunctionBody) : FunctionBody :=
  { b with params := b.params.map (Param.eraseEnums es), locals := b.locals.map (LocalVar.eraseEnums es),
           body := b.body.eraseEnums es }

def FunctionDecl.eraseEnums (es : Array EnumInfo) (f : FunctionDecl) : FunctionDecl :=
  { f with type := f.type.eraseEnums es, body := f.body.map (FunctionBody.eraseEnums es) }

/-- The program with each complete enumerated type replaced by its
compatible integer type, everywhere (see the module documentation). The
enum table is kept, unchanged. -/
def Program.eraseEnums (p : Program) : Program :=
  let es := p.enums
  { p with
    composites := p.composites.map (Composite.eraseEnums es)
    globals := p.globals.map (GlobalVar.eraseEnums es)
    functions := p.functions.map (FunctionDecl.eraseEnums es)
    typedefs := p.typedefs.map fun (n, q) => (n, q.eraseEnums es)
    sharedGlobals := p.sharedGlobals.map (GlobalVar.eraseEnums es)
    sharedFunctions := p.sharedFunctions.map (FunctionDecl.eraseEnums es) }

end LeanCFrontend.Ast
