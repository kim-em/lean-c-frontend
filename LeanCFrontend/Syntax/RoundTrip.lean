/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Syntax.Parser
import LeanCFrontend.Syntax.Print

/-!
# The parser-level round trip

`print` then `parse` gives back an equal syntax tree, with locations and
`paren` nodes erased (`eraseParens`): the printer parenthesises operands
where the grammar requires it, so `1[p]` prints as `(1)[p]`, which parses
with a `paren` node. Printing is idempotent.
-/

namespace LeanCFrontend.Syntax

namespace Erase

/-! The tree with every `Expr.paren` node replaced by its operand. -/

mutual

partial def eExpr : Expr → Expr
  | .paren _ e => eExpr e
  | e@(.ident ..) | e@(.int ..) | e@(.float ..) | e@(.char ..) | e@(.string ..) | e@(.bool ..)
  | e@(.nullptr _) | e@(.labelAddr ..) => e
  | .generic l c as => .generic l (eExpr c) (as.map eGenericAssoc)
  | .stmtExpr l b => .stmtExpr l (eStmt b)
  | .index l a i => .index l (eExpr a) (eExpr i)
  | .call l f as => .call l (eExpr f) (as.map eExpr)
  | .member l o f => .member l (eExpr o) f
  | .arrow l p f => .arrow l (eExpr p) f
  | .postInc l e => .postInc l (eExpr e)
  | .postDec l e => .postDec l (eExpr e)
  | .compoundLit l t is b => .compoundLit l (eTypeName t) (is.map eInitItem) b
  | .unary l op e => .unary l op (eExpr e)
  | .sizeofExpr l e => .sizeofExpr l (eExpr e)
  | .sizeofType l t => .sizeofType l (eTypeName t)
  | .alignofType l g t => .alignofType l g (eTypeName t)
  | .alignofExpr l e => .alignofExpr l (eExpr e)
  | .cast l t e => .cast l (eTypeName t) (eExpr e)
  | .binary l op a b => .binary l op (eExpr a) (eExpr b)
  | .cond l c t e => .cond l (eExpr c) (eExpr t) (eExpr e)
  | .assign l op a b => .assign l op (eExpr a) (eExpr b)
  | .comma l a b => .comma l (eExpr a) (eExpr b)
  | .vaArg l ap t => .vaArg l (eExpr ap) (eTypeName t)
  | .offsetof l t ds => .offsetof l (eTypeName t) (ds.map eDesignator)
  | .typesCompatible l a b => .typesCompatible l (eTypeName a) (eTypeName b)
  | .extension l e => .extension l (eExpr e)
  | .realImag l im e => .realImag l im (eExpr e)

partial def eGenericAssoc : GenericAssoc → GenericAssoc
  | .mk l t e => .mk l (t.map eTypeName) (eExpr e)

partial def eDesignator : Designator → Designator
  | .field l n => .field l n
  | .index l e => .index l (eExpr e)
  | .range l lo hi => .range l (eExpr lo) (eExpr hi)

partial def eInitItem : InitItem → InitItem
  | .mk ds i => .mk (ds.map eDesignator) (eInitializer i)

partial def eInitializer : Initializer → Initializer
  | .expr e => .expr (eExpr e)
  | .list l is => .list l (is.map eInitItem)

partial def eAttrArgs : AttrArgs → AttrArgs
  | .exprs es => .exprs (es.map eExpr)
  | a => a

partial def eAttribute : Attribute → Attribute
  | .mk l ns n args std => .mk l ns n (eAttrArgs args) std

partial def eTypeSpec : TypeSpec → TypeSpec
  | .struct l s => .struct l (eStructSpec s)
  | .enum l s => .enum l (eEnumSpec s)
  | .typeofExpr l u d e => .typeofExpr l u d (eExpr e)
  | .typeofType l u d t => .typeofType l u d (eTypeName t)
  | .atomic l t => .atomic l (eTypeName t)
  | t => t

partial def eDeclSpec : DeclSpec → DeclSpec
  | .type t => .type (eTypeSpec t)
  | .alignasType l t => .alignasType l (eTypeName t)
  | .alignasExpr l e => .alignasExpr l (eExpr e)
  | .attr a => .attr (eAttribute a)
  | s => s

partial def eStructSpec : StructSpec → StructSpec
  | .mk u as tag ms tr close =>
    .mk u (as.map eAttribute) tag (ms.map (·.map eStructMember)) (tr.map eAttribute) close

partial def eStructMember : StructMember → StructMember
  | .field l ss ds => .field l (ss.map eDeclSpec) (ds.map eStructDeclarator)
  | .staticAssert l c m => .staticAssert l (eExpr c) m
  | m => m

partial def eStructDeclarator : StructDeclarator → StructDeclarator
  | .mk l d w as => .mk l (d.map eDeclarator) (w.map eExpr) (as.map eAttribute)

partial def eEnumSpec : EnumSpec → EnumSpec
  | .mk as tag u es tr close =>
    .mk (as.map eAttribute) tag (u.map eTypeName) (es.map (·.map eEnumerator)) (tr.map eAttribute) close

partial def eEnumerator : Enumerator → Enumerator
  | .mk l n as v => .mk l n (as.map eAttribute) (v.map eExpr)

partial def ePointer : Pointer → Pointer
  | .mk l qs as => .mk l qs (as.map eAttribute)

partial def eDeclarator : Declarator → Declarator
  | .mk ps d => .mk (ps.map ePointer) (eDirectDecl d)

partial def eDirectDecl : DirectDecl → DirectDecl
  | .name l n as => .name l n (as.map eAttribute)
  | .abstract => .abstract
  | .paren l as d => .paren l (as.map eAttribute) (eDeclarator d)
  | .array l d qs st sz as => .array l (eDirectDecl d) qs st (eArraySize sz) (as.map eAttribute)
  | .func l d ps as => .func l (eDirectDecl d) (eParams ps) (as.map eAttribute)

partial def eArraySize : ArraySize → ArraySize
  | .expr e => .expr (eExpr e)
  | s => s

partial def eParams : Params → Params
  | .prototype ps v => .prototype (ps.map eParamDecl) v
  | p => p

partial def eParamDecl : ParamDecl → ParamDecl
  | .mk l ss d as => .mk l (ss.map eDeclSpec) (eDeclarator d) (as.map eAttribute)

partial def eTypeName : TypeName → TypeName
  | .mk l ss d => .mk l (ss.map eDeclSpec) (eDeclarator d)

partial def eInitDeclarator : InitDeclarator → InitDeclarator
  | .mk l lead d lbl as i =>
    .mk l (lead.map eAttribute) (eDeclarator d) lbl (as.map eAttribute) (i.map eInitializer)

partial def eDeclaration : Declaration → Declaration
  | .mk l ss is => .mk l (ss.map eDeclSpec) (is.map eInitDeclarator)
  | .staticAssert l c m => .staticAssert l (eExpr c) m

partial def eAsmOperand : AsmOperand → AsmOperand
  | .mk l n c e => .mk l n c (eExpr e)

partial def eAsmStmt : AsmStmt → AsmStmt
  | .mk l qs t ext outs ins cl lbls =>
    .mk l qs t ext (outs.map eAsmOperand) (ins.map eAsmOperand) cl lbls

partial def eForInit : ForInit → ForInit
  | .expr e => .expr (eExpr e)
  | .decl d => .decl (eDeclaration d)
  | ForInit.none => ForInit.none

partial def eBlockItem : BlockItem → BlockItem
  | .decl d => .decl (eDeclaration d)
  | .stmt s => .stmt (eStmt s)

partial def eStmt : Stmt → Stmt
  | .labeled l n as s => .labeled l n (as.map eAttribute) (eStmt s)
  | .case l e s => .case l (eExpr e) (eStmt s)
  | .caseRange l lo hi s => .caseRange l (eExpr lo) (eExpr hi) (eStmt s)
  | .default l s => .default l (eStmt s)
  | .compound l is => .compound l (is.map eBlockItem)
  | .expr l as e => .expr l (as.map eAttribute) (e.map eExpr)
  | .if l c t e => .if l (eExpr c) (eStmt t) (e.map eStmt)
  | .switch l e s => .switch l (eExpr e) (eStmt s)
  | .while l c s => .while l (eExpr c) (eStmt s)
  | .doWhile l s c => .doWhile l (eStmt s) (eExpr c)
  | .for l i c st s => .for l (eForInit i) (c.map eExpr) (st.map eExpr) (eStmt s)
  | .return l e => .return l (e.map eExpr)
  | .computedGoto l e => .computedGoto l (eExpr e)
  | .asm a => .asm (eAsmStmt a)
  | .withPragma l t s => .withPragma l t (eStmt s)
  | .attributed l as s => .attributed l (as.map eAttribute) (eStmt s)
  | s => s

end

def eExternalDecl : ExternalDecl → ExternalDecl
  | .decl d => .decl (eDeclaration d)
  | .func f =>
    .func { f with specs := f.specs.map eDeclSpec, decl := eDeclarator f.decl,
                   krDecls := f.krDecls.map eDeclaration, body := eStmt f.body }
  | d => d

end Erase

/-- The external declaration with its `paren` nodes erased. -/
def ExternalDecl.eraseParens (d : ExternalDecl) : ExternalDecl := Erase.eExternalDecl d

/-- The translation unit with its `paren` nodes erased. -/
def TranslationUnit.eraseParens (tu : TranslationUnit) : TranslationUnit :=
  { tu with decls := tu.decls.map Erase.eExternalDecl }

/-- Check the round trip on a parsed tree. Returns `none` on success, or a
description of the first difference. -/
def checkRoundTrip (d : Dialect) (tu : TranslationUnit) : Option String :=
  let text1 := Print.translationUnit tu (guardGnu := !d.gnu)
  let (tu2, ds) := parseText d "<round-trip>" text1
  if !ds.isEmpty then
    some s!"the printed tree does not re-parse: {ds[0]!.render}"
  else if tu2.decls.size != tu.decls.size then
    some s!"re-parsing gives {tu2.decls.size} external declarations, not {tu.decls.size}"
  else
    match (List.range tu.decls.size).find? (fun i =>
        !(tu.decls[i]!.eraseParens == tu2.decls[i]!.eraseParens)) with
    | some i =>
      some s!"external declaration {i} differs after the round trip:\n  {Print.externalDecl tu.decls[i]!}\n  {Print.externalDecl tu2.decls[i]!}"
    | none =>
      let text2 := Print.translationUnit tu2 (guardGnu := !d.gnu)
      if text1 != text2 then some "printing is not idempotent" else none

end LeanCFrontend.Syntax
