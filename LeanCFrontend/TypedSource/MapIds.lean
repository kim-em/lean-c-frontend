/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.TypedSource.Basic

/-!
# Renumbering the composites and enumerations of the typed source tree

Typing moves what it made while typing an expression that is checked but
not evaluated and that typing does not keep (`Elab.typedOnly`: the
payload string of `__builtin_nan`) to the program's source-only storage
(`Program.sourceOnly`), whose composites and enumerations have the ids from
`sourceIdBase` on: `IdMap.apply` gives the expression and the entries those
ids. Every type, composite id and subobject path in it is mapped.
-/

namespace LeanCFrontend.TypedSource

open LeanCFrontend.Ast (CType QualType FunType Composite Member SubobjectStep AtomicRMWOp LocalVar)

/-- A renumbering of composite and enumeration ids, and a renaming of the
references to objects with static storage (`glob`, of each
`VarRef.global` symbol or key). -/
structure IdMap where
  comp : Nat → Nat
  enum : Nat → Nat
  glob : String → String := id

namespace IdMap

mutual
partial def ctype (m : IdMap) : CType → CType
  | .void => .void
  | .int k => .int k
  | .enum id => .enum (m.enum id)
  | .float k => .float k
  | .complex k => .complex k
  | .pointer q => .pointer (m.qt q)
  | .array e n => .array (m.qt e) n
  | .function f => .function (m.fun f)
  | .composite id => .composite (m.comp id)
  | .nullptr => .nullptr
  | .atomic b size align => .atomic (m.ctype b) size align

partial def qt (m : IdMap) : QualType → QualType
  | .mk t q w => .mk (m.ctype t) q w

partial def «fun» (m : IdMap) : FunType → FunType
  | .mk r ps v p => .mk (m.qt r) (ps.map m.qt) v p
end

def composite (m : IdMap) (c : Composite) : Composite :=
  { c with members := c.members.map fun (mem : Member) => { mem with type := m.qt mem.type } }

def localVar (m : IdMap) (v : LocalVar) : LocalVar := { v with type := m.qt v.type }

def localDecl (m : IdMap) (d : LocalDecl) : LocalDecl := { d with var := m.localVar d.var }

def globalVar (m : IdMap) (g : Ast.GlobalVar) : Ast.GlobalVar := { g with type := m.qt g.type }

def path (m : IdMap) (p : Array SubobjectStep) : Array SubobjectStep :=
  p.map fun
    | .member c i => .member (m.comp c) i
    | .element i => .element i

def rmwOp (m : IdMap) : AtomicRMWOp → AtomicRMWOp
  | .arith op k ct tc fc fa => .arith op k (m.qt ct) tc fc fa
  | .nand k ct tc fc => .nand k (m.qt ct) tc fc
  | .ptrAdd sz sub addr => .ptrAdd sz sub addr
  | .intPtrAdd sz fc => .intPtrAdd sz fc

mutual
partial def expr (m : IdMap) : Expr → Expr
  | .mk n t c l s => .mk (m.node n) (m.qt t) c l s

partial def node (m : IdMap) : ExprNode → ExprNode
  | .paren e i => .paren (m.expr e) i
  | .sizeofExpr o v => .sizeofExpr (m.expr o) (m.expr v)
  | .offsetof t ds xs v =>
    .offsetof (m.qt t) (ds.map fun d => match d with
      | .member n p sp => .member n (p.map fun (c, i) => (m.comp c, i)) sp
      | .index i sp => .index i sp) (xs.map m.expr) (m.expr v)
  | .typesCompatible a b ab bb v =>
    .typesCompatible (m.qt a) (m.qt b) (ab.map fun (n, x) => (n, m.expr x)) (bb.map fun (n, x) => (n, m.expr x)) (m.expr v)
  | .alignofExpr o v => .alignofExpr (m.expr o) (m.expr v)
  | .unevaluatedBounds bs x => .unevaluatedBounds (bs.map fun (n, y) => (n, m.expr y)) (m.expr x)
  | .folded w v => .folded (m.expr w) (m.expr v)
  | .foldedArgs as x => .foldedArgs (as.map m.expr) (m.expr x)
  | .extension x => .extension (m.expr x)
  | .plus x => .plus (m.expr x)
  | .calleeWrappers ws x => .calleeWrappers ws (m.expr x)
  | .staticCompoundLit x => .staticCompoundLit (m.expr x)
  | .realImag i x => .realImag i (m.expr x)
  | .generic c x ts os i => .generic (m.expr c) (m.expr x) (ts.map (·.map m.qt)) (os.map m.expr) i
  | .builtinCall n as un l => .builtinCall n (as.map m.expr) (un.map m.expr) (match l with
    | .libCall s d c => .libCall s (m.fun d) (m.fun c)
    | .atomic a => .atomic (m.atomic a)
    | l => l)
  | .atomicCompound o l r a => .atomicCompound o (m.expr l) (r.map m.expr) (m.atomic a)
  | .atomicOp a => .atomicOp (m.atomic a)
  | .vlaSizeofExpr o sz ev => .vlaSizeofExpr (m.expr o) (m.expr sz) ev
  | .var (.global sym n) => .var (.global (m.glob sym) n)
  | .var v => .var v
  | .intConst v => .intConst v
  | .enumConst n v => .enumConst n v
  | .floatConst v => .floatConst v
  | .complexConst re im => .complexConst re im
  | .stringLit s => .stringLit s
  | .sizeofType t v e => .sizeofType (m.qt t) v e
  | .alignofType t v e => .alignofType (m.qt t) v e
  | .vlaSizeof t e => .vlaSizeof (m.qt t) (m.expr e)
  | .vlaBoundExpr b sz r => .vlaBoundExpr b (m.expr sz) (m.expr r)
  | .vmTypeName pre x => .vmTypeName (pre.map m.stmt) (m.expr x)
  | .conv k e fc fa rp => .conv k (m.expr e) fc fa rp
  | .unary op k e => .unary op k (m.expr e)
  | .logNot e => .logNot (m.expr e)
  | .arith op k a b fa => .arith op k (m.expr a) (m.expr b) fa
  | .cmp op k a b fa => .cmp op k (m.expr a) (m.expr b) fa
  | .ptrAdd p i sz sub => .ptrAdd (m.expr p) (m.expr i) sz sub
  | .ptrDiff a b sz => .ptrDiff (m.expr a) (m.expr b) sz
  | .vmPtrAdd p i sz sub => .vmPtrAdd (m.expr p) (m.expr i) (m.expr sz) sub
  | .vmPtrDiff a b sz => .vmPtrDiff (m.expr a) (m.expr b) (m.expr sz)
  | .logAnd a b => .logAnd (m.expr a) (m.expr b)
  | .logOr a b => .logOr (m.expr a) (m.expr b)
  | .cond c a b => .cond (m.expr c) (m.expr a) (m.expr b)
  | .comma a b => .comma (m.expr a) (m.expr b)
  | .deref e sub => .deref (m.expr e) sub
  | .addrOf e => .addrOf (m.expr e)
  | .labelAddr f l => .labelAddr f l
  | .member e c i => .member (m.expr e) (m.comp c) i
  | .bitField e c i => .bitField (m.expr e) (m.comp c) i
  | .complexPart im e => .complexPart im (m.expr e)
  | .assign a b => .assign (m.expr a) (m.expr b)
  | .compoundAssign op k a b ct tc fc fa => .compoundAssign op k (m.expr a) (m.expr b) (m.qt ct) tc fc fa
  | .ptrCompoundAssign a i sz sub => .ptrCompoundAssign (m.expr a) (m.expr i) sz sub
  | .intPtrAddAssign a p sz fc => .intPtrAddAssign (m.expr a) (m.expr p) sz fc
  | .incDec pre inc a k ct fa => .incDec pre inc (m.expr a) k (m.qt ct) fa
  | .ptrIncDec pre inc a sz => .ptrIncDec pre inc (m.expr a) sz
  | .vmPtrCompoundAssign a i sz sub => .vmPtrCompoundAssign (m.expr a) (m.expr i) (m.expr sz) sub
  | .vmPtrIncDec pre inc a sz => .vmPtrIncDec pre inc (m.expr a) (m.expr sz)
  | .call f as ft g => .call (m.expr f) (as.map m.expr) (m.fun ft) g
  | .builtin b as n fa => .builtin b (as.map m.expr) n fa
  | .vaArg e => .vaArg (m.expr e)
  | .compoundLit n i d => .compoundLit n (m.init i) (d.map m.localDecl)
  | .stmtExpr sc body v => .stmtExpr sc (body.map m.stmt) (v.map m.expr)
  | .stmtExprValue e d after => .stmtExprValue (m.expr e) (m.localDecl d) (after.map m.stmt)
  | .vaListCopy e d => .vaListCopy (m.expr e) (m.localDecl d)
  | .atomicLoad o ord buf => .atomicLoad (m.expr o) ord buf
  | .atomicStore o v ord buf => .atomicStore (m.expr o) (m.expr v) ord buf
  | .atomicExchange o v ord buf => .atomicExchange (m.expr o) (m.expr v) ord buf
  | .atomicRMW op o v fo ord => .atomicRMW (m.rmwOp op) (m.expr o) (m.expr v) fo ord
  | .atomicCompareExchange o e d w s f buf wb =>
    .atomicCompareExchange (m.expr o) (m.expr e) (m.expr d) w s f buf wb
  | .atomicFence o => .atomicFence o
  | .atomicSignalFence o => .atomicSignalFence o

partial def atomic (m : IdMap) (a : AtomicLowering) : AtomicLowering :=
  a.map m.expr (fun f => { f with declared := m.fun f.declared, called := m.fun f.called }) m.rmwOp m.localDecl

-- (A folded value, an AST expression, is kept as typing folded it, as the
-- objects' `Ast.GlobalVar`s are.)
partial def init (m : IdMap) (i : Init) : Init := i.map m.expr m.step (d := m.localDecl) (q := m.qt)

partial def step (m : IdMap) : InitStep → InitStep
  | .store p v => .store (m.path p) (m.expr v)
  | .zero p => .zero (m.path p)
  | .string p us n => .string (m.path p) us n

partial def stmt (m : IdMap) : Stmt → Stmt
  | .expr e => .expr (m.expr e)
  | .init n steps => .init n (steps.map m.step)
  | .initObject n t i => .initObject n (m.qt t) (m.init i)
  | .block sc body => .block sc (body.map m.stmt)
  | .seq body => .seq (body.map m.stmt)
  | .declare d => .declare (m.localDecl d)
  | .ite c t e => .ite (m.expr c) (m.stmt t) (e.map m.stmt)
  | .while c b => .while (m.expr c) (m.stmt b)
  | .doWhile b c => .doWhile (m.stmt b) (m.expr c)
  | .for c s b i => .for (c.map m.expr) (s.map m.expr) (m.stmt b) i
  | .switch e b => .switch (m.expr e) (m.stmt b)
  | .case lo hi s => .case lo hi (m.stmt s)
  | .default s => .default (m.stmt s)
  | .label n s => .label n (m.stmt s)
  | .goto n => .goto n
  | .computedGoto e => .computedGoto (m.expr e)
  | .break => .break
  | .continue => .continue
  | .ret e => .ret (e.map m.expr)
  | .null => .null
  | .vlaBound b e d => .vlaBound b (m.expr e) (d.map m.localDecl)
  | .typeofOperand o v => .typeofOperand (m.expr o) (m.expr v)
  | .vlaAlloc n e al => .vlaAlloc n (m.expr e) al
  | .vlaObject n t sz al loc => .vlaObject n (m.qt t) sz al loc
  | .vmStatic s t => .vmStatic s (m.qt t)
  | .typedef n t => .typedef n (m.qt t)
  | .asm a outs ins => .asm a (outs.map m.expr) (ins.map m.expr)
  | .pragma d => .pragma d
end

def staticObjInit (m : IdMap) (oi : StaticObjInit) : StaticObjInit := { oi with init := m.init oi.init }

/-- A kept constant expression (`ConstExpr`), with the enumeration of an
enumerator's value mapped too. -/
def constExpr (m : IdMap) (c : ConstExpr) : ConstExpr :=
  { c with expr := m.expr c.expr,
           site := match c.site with
             | .enumerator id n => .enumerator (m.enum id) n
             | s => s }

def functionDecl (m : IdMap) (f : FunctionDecl) : FunctionDecl :=
  { f with type := m.fun f.type,
           body := f.body.map fun b =>
             { b with body := m.stmt b.body, ret := m.qt b.ret,
                      typeofOperands := b.typeofOperands.map m.expr,
                      constExprs := b.constExprs.map m.constExpr,
                      writtenParts := b.writtenParts.map (·.mapExpr m.expr m.qt) } }

/-- The source-only storage `so` with every entry mapped. -/
def sourceOnly (m : IdMap) (so : SourceOnly) : SourceOnly :=
  { composites := so.composites.map m.composite, enums := so.enums,
    strings := so.strings, globals := so.globals.map m.globalVar,
    globalInits := so.globalInits.map (·.map m.staticObjInit),
    functions := so.functions.map m.functionDecl, locals := so.locals.map m.localVar }

end IdMap

end LeanCFrontend.TypedSource
