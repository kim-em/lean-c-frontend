/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.TypedSource.Basic

/-!
# Lowering of expressions and statements

The part of lowering (`TypedSource.lower`) that maps the typed source
tree's expressions, initialisation steps and statements to the AST's: each
node becomes the AST node of the same name, and a `paren` node becomes the
expression it contains. It is total and structural, so that a proof can
unfold it.
-/

namespace LeanCFrontend.TypedSource

/-- The AST of `sizeof x` for an operand `x` of variable length array type
(lowered) and the size `sz` (lowered), of type `ty` at `loc`
(`ExprNode.vlaSizeofExpr`): `vlaSizeof`, after the evaluation of the
operand, converted to `void`, when `evaluate` (C11 6.5.3.4p2). The operand
is an array, which the evaluation decays. -/
def lowerVlaSizeof (x sz : Ast.Expr) (evaluate : Bool) (ty : Ast.QualType) (loc : SrcPos) : Ast.Expr :=
  let s : Ast.Expr := .mk (.vlaSizeof x.ty sz) ty .rvalue loc
  if !evaluate then s else
  let d : Ast.Expr := match x.ty.ty with
    | .array elem _ => .mk (.conv .arrayDecay x false false) (.ofType (.pointer elem)) .rvalue x.loc
    | _ => x
  .mk (.comma (.mk (.conv .toVoid d false false) (.ofType .void) .rvalue loc) s) ty .rvalue loc

mutual

/-- The AST expression of a typed expression. -/
def Expr.toAst : Expr → Ast.Expr
  | .mk (.paren x _) _ _ _ _ => x.toAst
  | .mk (.sizeofExpr _ v) _ _ _ _ => v.toAst
  | .mk (.vlaSizeofExpr x sz ev) ty _ loc _ => lowerVlaSizeof x.toAst sz.toAst ev ty loc
  | .mk n ty cat loc _ => .mk n.toAst ty cat loc

/-- The AST node of a typed node (other than `paren`, which `Expr.toAst`
removes: here, the node of the expression inside it). -/
def ExprNode.toAst : ExprNode → Ast.ExprNode
  | .paren x _ => x.toAst.node
  | .sizeofExpr _ v => v.toAst.node
  -- (`Expr.toAst` lowers it with the node's type and position, which are
  -- the size's.)
  | .vlaSizeofExpr x sz ev => (lowerVlaSizeof x.toAst sz.toAst ev sz.ty sz.loc).node
  | .var v => .var v
  | .intConst value => .intConst value
  | .floatConst v => .floatConst v
  | .complexConst re im => .complexConst re im
  | .stringLit symbol => .stringLit symbol
  | .sizeofType operand value => .sizeofType operand value
  | .alignofType operand value => .alignofType operand value
  | .vlaSizeof operand size => .vlaSizeof operand (size.toAst)
  | .vlaBoundExpr bound size rest => .vlaBoundExpr bound (size.toAst) (rest.toAst)
  | .conv kind e fromCast fenvAccess => .conv kind (e.toAst) fromCast fenvAccess
  | .unary op kind e => .unary op kind (e.toAst)
  | .logNot e => .logNot (e.toAst)
  | .arith op kind lhs rhs fenvAccess => .arith op kind (lhs.toAst) (rhs.toAst) fenvAccess
  | .cmp op kind lhs rhs fenvAccess => .cmp op kind (lhs.toAst) (rhs.toAst) fenvAccess
  | .ptrAdd ptr idx elemSize subtract => .ptrAdd (ptr.toAst) (idx.toAst) elemSize subtract
  | .ptrDiff lhs rhs elemSize => .ptrDiff (lhs.toAst) (rhs.toAst) elemSize
  | .vmPtrAdd ptr idx elemSize subtract => .vmPtrAdd (ptr.toAst) (idx.toAst) (elemSize.toAst) subtract
  | .vmPtrDiff lhs rhs elemSize => .vmPtrDiff (lhs.toAst) (rhs.toAst) (elemSize.toAst)
  | .logAnd lhs rhs => .logAnd (lhs.toAst) (rhs.toAst)
  | .logOr lhs rhs => .logOr (lhs.toAst) (rhs.toAst)
  | .cond c t e => .cond (c.toAst) (t.toAst) (e.toAst)
  | .comma lhs rhs => .comma (lhs.toAst) (rhs.toAst)
  | .deref e subscript => .deref (e.toAst) subscript
  | .addrOf e => .addrOf (e.toAst)
  | .member e composite index => .member (e.toAst) composite index
  | .bitField e composite index => .bitField (e.toAst) composite index
  | .complexPart imag e => .complexPart imag (e.toAst)
  | .assign lhs rhs => .assign (lhs.toAst) (rhs.toAst)
  | .compoundAssign op kind lhs rhs computeType toCompute fromCompute fenvAccess => .compoundAssign op kind (lhs.toAst) (rhs.toAst) computeType toCompute fromCompute fenvAccess
  | .ptrCompoundAssign lhs idx elemSize subtract => .ptrCompoundAssign (lhs.toAst) (idx.toAst) elemSize subtract
  | .intPtrAddAssign lhs ptr elemSize fromCompute => .intPtrAddAssign (lhs.toAst) (ptr.toAst) elemSize fromCompute
  | .incDec pre inc lhs kind computeType fenvAccess => .incDec pre inc (lhs.toAst) kind computeType fenvAccess
  | .ptrIncDec pre inc lhs elemSize => .ptrIncDec pre inc (lhs.toAst) elemSize
  | .vmPtrCompoundAssign lhs idx elemSize subtract => .vmPtrCompoundAssign (lhs.toAst) (idx.toAst) (elemSize.toAst) subtract
  | .vmPtrIncDec pre inc lhs elemSize => .vmPtrIncDec pre inc (lhs.toAst) (elemSize.toAst)
  | .call fn args fnType => .call (fn.toAst) (args.attach.map fun ⟨x, _⟩ => x.toAst) fnType
  | .builtin b args name fenvAccess => .builtin b (args.attach.map fun ⟨x, _⟩ => x.toAst) name fenvAccess
  | .vaArg ap => .vaArg (ap.toAst)
  | .compoundLit name init => .compoundLit name (init.attach.map fun ⟨x, _⟩ => x.toAst)
  | .stmtExpr locals body value => .stmtExpr locals (body.attach.map fun ⟨x, _⟩ => x.toAst) (value.attach.map fun ⟨x, _⟩ => x.toAst)
  | .atomicLoad obj order buffer => .atomicLoad (obj.toAst) order buffer
  | .atomicStore obj val order buffer => .atomicStore (obj.toAst) (val.toAst) order buffer
  | .atomicExchange obj val order buffer => .atomicExchange (obj.toAst) (val.toAst) order buffer
  | .atomicRMW op obj val fetchOld order => .atomicRMW op (obj.toAst) (val.toAst) fetchOld order
  | .atomicCompareExchange obj expected desired weak success failure buffer writeBack => .atomicCompareExchange (obj.toAst) (expected.toAst) (desired.toAst) weak success failure buffer writeBack
  | .atomicFence order => .atomicFence order
  | .atomicSignalFence order => .atomicSignalFence order

def InitStep.toAst : InitStep → Ast.InitStep
  | .store path value => .store path (value.toAst)
  | .zero path => .zero path
  | .string path units count => .string path units count

def Stmt.toAst : Stmt → Ast.Stmt
  | .expr e => .expr (e.toAst)
  | .init name steps => .init name (steps.attach.map fun ⟨x, _⟩ => x.toAst)
  | .block locals body => .block locals (body.attach.map fun ⟨x, _⟩ => x.toAst)
  | .ite c t e => .ite (c.toAst) (t.toAst) (e.toAst)
  | .while c body => .while (c.toAst) (body.toAst)
  | .doWhile body c => .doWhile (body.toAst) (c.toAst)
  | .«for» cond step body init => .«for» (cond.attach.map fun ⟨x, _⟩ => x.toAst) (step.attach.map fun ⟨x, _⟩ => x.toAst) (body.toAst) init
  | .switch e body => .switch (e.toAst) (body.toAst)
  | .case lo hi s => .case lo hi (s.toAst)
  | .default s => .default (s.toAst)
  | .label name s => .label name (s.toAst)
  | .goto name => .goto name
  | .«break» => .«break»
  | .«continue» => .«continue»
  | .ret e => .ret (e.attach.map fun ⟨x, _⟩ => x.toAst)
  | .null => .null
  | .vlaBound bound size => .vlaBound bound (size.toAst)
  | .vlaAlloc name size align => .vlaAlloc name (size.toAst) align
  | .vlaFree names => .vlaFree names
  | .vlaExit names jump => .vlaExit names (jump.toAst)
  | .vmDecl name => .vmDecl name
  | .vmStatic symbol type => .vmStatic symbol type
  | .asm info outputs inputs => .asm info (outputs.attach.map fun ⟨x, _⟩ => x.toAst) (inputs.attach.map fun ⟨x, _⟩ => x.toAst)
  | .pragma directive => .pragma directive

end

mutual

/-- The typed expression of an AST expression, without spans (for the
values typing takes from the AST's tables, such as a named constant's). -/
def Expr.ofAst : Ast.Expr → Expr
  | .mk n ty cat loc => .mk (ExprNode.ofAst n) ty cat loc {}

def ExprNode.ofAst : Ast.ExprNode → ExprNode
  | .var v => .var v
  | .intConst value => .intConst value
  | .floatConst v => .floatConst v
  | .complexConst re im => .complexConst re im
  | .stringLit symbol => .stringLit symbol
  | .sizeofType operand value => .sizeofType operand value
  | .alignofType operand value => .alignofType operand value
  | .vlaSizeof operand size => .vlaSizeof operand (Expr.ofAst size)
  | .vlaBoundExpr bound size rest => .vlaBoundExpr bound (Expr.ofAst size) (Expr.ofAst rest)
  | .conv kind e fromCast fenvAccess => .conv kind (Expr.ofAst e) fromCast fenvAccess
  | .unary op kind e => .unary op kind (Expr.ofAst e)
  | .logNot e => .logNot (Expr.ofAst e)
  | .arith op kind lhs rhs fenvAccess => .arith op kind (Expr.ofAst lhs) (Expr.ofAst rhs) fenvAccess
  | .cmp op kind lhs rhs fenvAccess => .cmp op kind (Expr.ofAst lhs) (Expr.ofAst rhs) fenvAccess
  | .ptrAdd ptr idx elemSize subtract => .ptrAdd (Expr.ofAst ptr) (Expr.ofAst idx) elemSize subtract
  | .ptrDiff lhs rhs elemSize => .ptrDiff (Expr.ofAst lhs) (Expr.ofAst rhs) elemSize
  | .vmPtrAdd ptr idx elemSize subtract => .vmPtrAdd (Expr.ofAst ptr) (Expr.ofAst idx) (Expr.ofAst elemSize) subtract
  | .vmPtrDiff lhs rhs elemSize => .vmPtrDiff (Expr.ofAst lhs) (Expr.ofAst rhs) (Expr.ofAst elemSize)
  | .logAnd lhs rhs => .logAnd (Expr.ofAst lhs) (Expr.ofAst rhs)
  | .logOr lhs rhs => .logOr (Expr.ofAst lhs) (Expr.ofAst rhs)
  | .cond c t e => .cond (Expr.ofAst c) (Expr.ofAst t) (Expr.ofAst e)
  | .comma lhs rhs => .comma (Expr.ofAst lhs) (Expr.ofAst rhs)
  | .deref e subscript => .deref (Expr.ofAst e) subscript
  | .addrOf e => .addrOf (Expr.ofAst e)
  | .member e composite index => .member (Expr.ofAst e) composite index
  | .bitField e composite index => .bitField (Expr.ofAst e) composite index
  | .complexPart imag e => .complexPart imag (Expr.ofAst e)
  | .assign lhs rhs => .assign (Expr.ofAst lhs) (Expr.ofAst rhs)
  | .compoundAssign op kind lhs rhs computeType toCompute fromCompute fenvAccess => .compoundAssign op kind (Expr.ofAst lhs) (Expr.ofAst rhs) computeType toCompute fromCompute fenvAccess
  | .ptrCompoundAssign lhs idx elemSize subtract => .ptrCompoundAssign (Expr.ofAst lhs) (Expr.ofAst idx) elemSize subtract
  | .intPtrAddAssign lhs ptr elemSize fromCompute => .intPtrAddAssign (Expr.ofAst lhs) (Expr.ofAst ptr) elemSize fromCompute
  | .incDec pre inc lhs kind computeType fenvAccess => .incDec pre inc (Expr.ofAst lhs) kind computeType fenvAccess
  | .ptrIncDec pre inc lhs elemSize => .ptrIncDec pre inc (Expr.ofAst lhs) elemSize
  | .vmPtrCompoundAssign lhs idx elemSize subtract => .vmPtrCompoundAssign (Expr.ofAst lhs) (Expr.ofAst idx) (Expr.ofAst elemSize) subtract
  | .vmPtrIncDec pre inc lhs elemSize => .vmPtrIncDec pre inc (Expr.ofAst lhs) (Expr.ofAst elemSize)
  | .call fn args fnType => .call (Expr.ofAst fn) (args.attach.map fun ⟨x, _⟩ => Expr.ofAst x) fnType
  | .builtin b args name fenvAccess => .builtin b (args.attach.map fun ⟨x, _⟩ => Expr.ofAst x) name fenvAccess
  | .vaArg ap => .vaArg (Expr.ofAst ap)
  | .compoundLit name init => .compoundLit name (init.attach.map fun ⟨x, _⟩ => InitStep.ofAst x)
  | .stmtExpr locals body value => .stmtExpr locals (body.attach.map fun ⟨x, _⟩ => Stmt.ofAst x) (value.attach.map fun ⟨x, _⟩ => Expr.ofAst x)
  | .atomicLoad obj order buffer => .atomicLoad (Expr.ofAst obj) order buffer
  | .atomicStore obj val order buffer => .atomicStore (Expr.ofAst obj) (Expr.ofAst val) order buffer
  | .atomicExchange obj val order buffer => .atomicExchange (Expr.ofAst obj) (Expr.ofAst val) order buffer
  | .atomicRMW op obj val fetchOld order => .atomicRMW op (Expr.ofAst obj) (Expr.ofAst val) fetchOld order
  | .atomicCompareExchange obj expected desired weak success failure buffer writeBack => .atomicCompareExchange (Expr.ofAst obj) (Expr.ofAst expected) (Expr.ofAst desired) weak success failure buffer writeBack
  | .atomicFence order => .atomicFence order
  | .atomicSignalFence order => .atomicSignalFence order

def InitStep.ofAst : Ast.InitStep → InitStep
  | .store path value => .store path (Expr.ofAst value)
  | .zero path => .zero path
  | .string path units count => .string path units count

def Stmt.ofAst : Ast.Stmt → Stmt
  | .expr e => .expr (Expr.ofAst e)
  | .init name steps => .init name (steps.attach.map fun ⟨x, _⟩ => InitStep.ofAst x)
  | .block locals body => .block locals (body.attach.map fun ⟨x, _⟩ => Stmt.ofAst x)
  | .ite c t e => .ite (Expr.ofAst c) (Stmt.ofAst t) (Stmt.ofAst e)
  | .while c body => .while (Expr.ofAst c) (Stmt.ofAst body)
  | .doWhile body c => .doWhile (Stmt.ofAst body) (Expr.ofAst c)
  | .«for» cond step body init => .«for» (cond.attach.map fun ⟨x, _⟩ => Expr.ofAst x) (step.attach.map fun ⟨x, _⟩ => Expr.ofAst x) (Stmt.ofAst body) init
  | .switch e body => .switch (Expr.ofAst e) (Stmt.ofAst body)
  | .case lo hi s => .case lo hi (Stmt.ofAst s)
  | .default s => .default (Stmt.ofAst s)
  | .label name s => .label name (Stmt.ofAst s)
  | .goto name => .goto name
  | .«break» => .«break»
  | .«continue» => .«continue»
  | .ret e => .ret (e.attach.map fun ⟨x, _⟩ => Expr.ofAst x)
  | .null => .null
  | .vlaBound bound size => .vlaBound bound (Expr.ofAst size)
  | .vlaAlloc name size align => .vlaAlloc name (Expr.ofAst size) align
  | .vlaFree names => .vlaFree names
  | .vlaExit names jump => .vlaExit names (Stmt.ofAst jump)
  | .vmDecl name => .vmDecl name
  | .vmStatic symbol type => .vmStatic symbol type
  | .asm info outputs inputs => .asm info (outputs.attach.map fun ⟨x, _⟩ => Expr.ofAst x) (inputs.attach.map fun ⟨x, _⟩ => Expr.ofAst x)
  | .pragma directive => .pragma directive

end

def FunctionBody.toAst (b : FunctionBody) : Ast.FunctionBody :=
  { params := b.params, locals := b.locals, knr := b.knr, body := b.body.toAst }

def FunctionDecl.toAst (f : FunctionDecl) : Ast.FunctionDecl :=
  { name := f.name, symbol := f.symbol, type := f.type, linkage := f.linkage,
    definition := f.definition, isInline := f.isInline, noreturn := f.noreturn,
    alwaysInline := f.alwaysInline, noinline := f.noinline, attrs := f.attrs,
    body := f.body.map (·.toAst), align := f.align, loc := f.loc, outputLoc := f.outputLoc,
    declLocs := f.declLocs, ownAttrs := f.ownAttrs }


/-! The lowering that the constant evaluator sees (`Elab.evalIntConst`,
`Elab.namedConstant`), in time proportional to the part of the expression
that it inspects: a node it evaluates through (conversions, operators,
conditionals, member paths) is lowered with its operands; a builtin call
with its arguments, in full; any other node with its constructor and
fields, but with default operands, since the evaluator rejects it by its
constructor alone. -/

mutual
partial def Expr.toAstConst : Expr → Ast.Expr
  | .mk (.paren x _) _ _ _ _ => x.toAstConst
  | .mk (.sizeofExpr _ v) _ _ _ _ => v.toAstConst
  | .mk (.vlaSizeofExpr x sz ev) ty _ loc _ => lowerVlaSizeof x.toAstConst sz.toAstConst ev ty loc
  | .mk n ty cat loc _ => .mk n.toAstConst ty cat loc

partial def ExprNode.toAstConst : ExprNode → Ast.ExprNode
  | .paren x _ => x.toAstConst.node
  | .sizeofExpr _ v => v.toAstConst.node
  | .vlaSizeofExpr x sz ev => (lowerVlaSizeof x.toAstConst sz.toAstConst ev sz.ty sz.loc).node
  | .var v => .var v
  | .intConst value => .intConst value
  | .floatConst v => .floatConst v
  | .complexConst re im => .complexConst re im
  | .stringLit symbol => .stringLit symbol
  | .sizeofType operand value => .sizeofType operand value
  | .alignofType operand value => .alignofType operand value
  | .vlaSizeof operand size => .vlaSizeof operand (size.toAstConst)
  | .vlaBoundExpr bound size rest => .vlaBoundExpr bound (size.toAstConst) (rest.toAstConst)
  | .conv kind e fromCast fenvAccess => .conv kind (e.toAstConst) fromCast fenvAccess
  | .unary op kind e => .unary op kind (e.toAstConst)
  | .logNot e => .logNot (e.toAstConst)
  | .arith op kind lhs rhs fenvAccess => .arith op kind (lhs.toAstConst) (rhs.toAstConst) fenvAccess
  | .cmp op kind lhs rhs fenvAccess => .cmp op kind (lhs.toAstConst) (rhs.toAstConst) fenvAccess
  | .ptrAdd _ _ elemSize subtract => .ptrAdd (default) (default) elemSize subtract
  | .ptrDiff _ _ elemSize => .ptrDiff (default) (default) elemSize
  | .vmPtrAdd _ _ _ subtract => .vmPtrAdd (default) (default) (default) subtract
  | .vmPtrDiff _ _ _ => .vmPtrDiff (default) (default) (default)
  | .logAnd lhs rhs => .logAnd (lhs.toAstConst) (rhs.toAstConst)
  | .logOr lhs rhs => .logOr (lhs.toAstConst) (rhs.toAstConst)
  | .cond c t e => .cond (c.toAstConst) (t.toAstConst) (e.toAstConst)
  | .comma lhs rhs => .comma (lhs.toAstConst) (rhs.toAstConst)
  | .deref _ subscript => .deref (default) subscript
  | .addrOf _ => .addrOf (default)
  | .member e composite index => .member (e.toAstConst) composite index
  | .bitField e composite index => .bitField (e.toAstConst) composite index
  | .complexPart imag _ => .complexPart imag (default)
  | .assign _ _ => .assign (default) (default)
  | .compoundAssign op kind _ _ computeType toCompute fromCompute fenvAccess => .compoundAssign op kind (default) (default) computeType toCompute fromCompute fenvAccess
  | .ptrCompoundAssign _ _ elemSize subtract => .ptrCompoundAssign (default) (default) elemSize subtract
  | .intPtrAddAssign _ _ elemSize fromCompute => .intPtrAddAssign (default) (default) elemSize fromCompute
  | .incDec pre inc _ kind computeType fenvAccess => .incDec pre inc (default) kind computeType fenvAccess
  | .ptrIncDec pre inc _ elemSize => .ptrIncDec pre inc (default) elemSize
  | .vmPtrCompoundAssign _ _ _ subtract => .vmPtrCompoundAssign (default) (default) (default) subtract
  | .vmPtrIncDec pre inc _ _ => .vmPtrIncDec pre inc (default) (default)
  | .call _ _ fnType => .call (default) #[] fnType
  | .builtin b args name fenvAccess => .builtin b (args.map (·.toAst)) name fenvAccess
  | .vaArg _ => .vaArg (default)
  | .compoundLit name _ => .compoundLit name #[]
  | .stmtExpr locals _ _ => .stmtExpr locals #[] none
  | .atomicLoad _ order buffer => .atomicLoad (default) order buffer
  | .atomicStore _ _ order buffer => .atomicStore (default) (default) order buffer
  | .atomicExchange _ _ order buffer => .atomicExchange (default) (default) order buffer
  | .atomicRMW op _ _ fetchOld order => .atomicRMW op (default) (default) fetchOld order
  | .atomicCompareExchange _ _ _ weak success failure buffer writeBack => .atomicCompareExchange (default) (default) (default) weak success failure buffer writeBack
  | .atomicFence order => .atomicFence order
  | .atomicSignalFence order => .atomicSignalFence order
end

end LeanCFrontend.TypedSource
