/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Syntax.Cst

/-!
# The nodes of a concrete syntax tree

Every node of a tree that has a location of its own (`Syntax.Loc`), in
the order of a pre-order walk, with the node itself for the expressions,
statements and external declarations, which the reconstruction test
re-parses (PLAN.md, *Source fidelity*), and the kind of the others, for
messages.
-/

namespace LeanCFrontend.Syntax

/-- A node of the tree, for `TranslationUnit.nodes`. -/
inductive NodeRef where
  | expr (e : Expr)
  | stmt (s : Stmt)
  /-- A statement that is a block item, which the parser reads as one
  (`Syntax.Entry.blockItem`). -/
  | item (s : Stmt)
  | externalDecl (d : ExternalDecl)
  | attribute (a : Attribute)
  /-- A node of another kind, by the name of its type. -/
  | other (kind : String)
  deriving Inhabited

/-- The name of a node's kind, for messages. -/
def NodeRef.kind : NodeRef → String
  | .expr _ => "expression"
  | .stmt _ | .item _ => "statement"
  | .externalDecl _ => "external declaration"
  | .attribute _ => "attribute"
  | .other k => k

namespace Nodes

abbrev Acc := Array (Loc × NodeRef)

section
-- `prune`: whether the walk skips the nodes of each statement
-- expression's body (the statement expression's own node is visited): a
-- walk of the nodes of an expression that are not in a statement
-- expression in it, linear in the size of the expression
-- (`Elab.noOwnCompoundLit`).
variable (prune : Bool)

mutual

partial def cExpr (acc : Acc) (e : Expr) : Acc :=
  let acc := acc.push (e.loc, .expr e)
  match e with
  | .ident .. | .int .. | .float .. | .char .. | .string .. | .bool .. | .nullptr _
  | .labelAddr .. => acc
  | .paren _ e | .postInc _ e | .postDec _ e | .unary _ _ e | .sizeofExpr _ e
  | .alignofExpr _ e | .extension _ e | .realImag _ _ e | .member _ e _ | .arrow _ e _ =>
    cExpr acc e
  | .generic _ c as => as.foldl cGenericAssoc (cExpr acc c)
  | .stmtExpr _ b => if prune then acc else cStmt acc b
  | .index _ a i => cExpr (cExpr acc a) i
  | .call _ f as => as.foldl cExpr (cExpr acc f)
  | .compoundLit _ t is _ => is.foldl cInitItem (cTypeName acc t)
  | .sizeofType _ t | .alignofType _ _ t => cTypeName acc t
  | .cast _ t e => cExpr (cTypeName acc t) e
  | .binary _ _ a b | .assign _ _ a b | .comma _ a b => cExpr (cExpr acc a) b
  | .cond _ c t e => cExpr (cExpr (cExpr acc c) t) e
  | .vaArg _ ap t => cTypeName (cExpr acc ap) t
  | .offsetof _ t ds => ds.foldl cDesignator (cTypeName acc t)
  | .typesCompatible _ a b => cTypeName (cTypeName acc a) b

partial def cGenericAssoc (acc : Acc) : GenericAssoc → Acc
  | a@(.mk l t e) =>
    let acc := acc.push (l, .other "generic association")
    let _ := a
    cExpr (match t with | some t => cTypeName acc t | none => acc) e

partial def cDesignator (acc : Acc) (d : Designator) : Acc :=
  let acc := acc.push (d.loc, .other "designator")
  match d with
  | .field .. => acc
  | .index _ e => cExpr acc e
  | .range _ lo hi => cExpr (cExpr acc lo) hi

partial def cInitItem (acc : Acc) (it : InitItem) : Acc :=
  let acc := acc.push (it.loc, .other "initializer item")
  match it with
  | .mk ds i => cInitializer (ds.foldl cDesignator acc) i

partial def cInitializer (acc : Acc) : Initializer → Acc
  | .expr e => cExpr acc e
  | .list l is => is.foldl cInitItem (acc.push (l, .other "initializer list"))

partial def cAttribute (acc : Acc) : Attribute → Acc
  | a@(.mk l _ _ args _) =>
    let acc := acc.push (l, .attribute a)
    match args with
    | .exprs es => es.foldl cExpr acc
    | _ => acc

partial def cTypeSpec (acc : Acc) (t : TypeSpec) : Acc :=
  let acc := acc.push (t.loc, .other "type specifier")
  match t with
  | .struct _ s => cStructSpec acc s
  | .enum _ s => cEnumSpec acc s
  | .typeofExpr _ _ _ e => cExpr acc e
  | .typeofType _ _ _ t | .atomic _ t => cTypeName acc t
  | _ => acc

partial def cDeclSpec (acc : Acc) (s : DeclSpec) : Acc :=
  match s with
  | .type t => cTypeSpec acc t
  | .attr a => cAttribute acc a
  | .alignasType l t => cTypeName (acc.push (l, .other "alignment specifier")) t
  | .alignasExpr l e => cExpr (acc.push (l, .other "alignment specifier")) e
  | s => acc.push (s.loc, .other "declaration specifier")

partial def cStructSpec (acc : Acc) : StructSpec → Acc
  | .mk _ as _ ms tr _ =>
    let acc := as.foldl cAttribute acc
    let acc := match ms with
      | some ms => ms.foldl cStructMember acc
      | none => acc
    tr.foldl cAttribute acc

partial def cStructMember (acc : Acc) (m : StructMember) : Acc :=
  let acc := acc.push (m.loc, .other "member declaration")
  match m with
  | .field _ ss ds => ds.foldl cStructDeclarator (ss.foldl cDeclSpec acc)
  | .staticAssert _ c _ => cExpr acc c
  | .pragma .. => acc

partial def cStructDeclarator (acc : Acc) : StructDeclarator → Acc
  | .mk l d w as =>
    let acc := acc.push (l, .other "member declarator")
    let acc := match d with
      | some d => cDeclarator acc d
      | none => acc
    let acc := match w with
      | some w => cExpr acc w
      | none => acc
    as.foldl cAttribute acc

partial def cEnumSpec (acc : Acc) : EnumSpec → Acc
  | .mk as _ u es tr _ =>
    let acc := as.foldl cAttribute acc
    let acc := match u with
      | some t => cTypeName acc t
      | none => acc
    let acc := match es with
      | some es => es.foldl cEnumerator acc
      | none => acc
    tr.foldl cAttribute acc

partial def cEnumerator (acc : Acc) : Enumerator → Acc
  | .mk l _ as v =>
    let acc := as.foldl cAttribute (acc.push (l, .other "enumerator"))
    match v with
    | some v => cExpr acc v
    | none => acc

partial def cPointer (acc : Acc) : Pointer → Acc
  | .mk l _ as => as.foldl cAttribute (acc.push (l, .other "pointer"))

partial def cDeclarator (acc : Acc) (dcl : Declarator) : Acc :=
  let acc := match dcl.loc? with
    | some l => acc.push (l, .other "declarator")
    | none => acc
  match dcl with
  | .mk ps d => cDirectDecl (ps.foldl cPointer acc) d

partial def cDirectDecl (acc : Acc) (d : DirectDecl) : Acc :=
  let acc := match d.loc? with
    | some l => acc.push (l, .other "direct declarator")
    | none => acc
  match d with
  | .name _ _ as => as.foldl cAttribute acc
  | .abstract => acc
  | .paren _ as d => cDeclarator (as.foldl cAttribute acc) d
  | .array _ d _ _ sz as =>
    let acc := cDirectDecl acc d
    let acc := match sz with
      | .expr e => cExpr acc e
      | _ => acc
    as.foldl cAttribute acc
  | .func _ d ps as =>
    let acc := cDirectDecl acc d
    let acc := match ps with
      | .prototype ps _ => ps.foldl cParamDecl acc
      | _ => acc
    as.foldl cAttribute acc

partial def cParamDecl (acc : Acc) : ParamDecl → Acc
  | .mk l ss d as =>
    as.foldl cAttribute (cDeclarator (ss.foldl cDeclSpec (acc.push (l, .other "parameter"))) d)

partial def cTypeName (acc : Acc) : TypeName → Acc
  | .mk l ss d => cDeclarator (ss.foldl cDeclSpec (acc.push (l, .other "type name"))) d

partial def cInitDeclarator (acc : Acc) : InitDeclarator → Acc
  | .mk l lead d _ as i =>
    let acc := lead.foldl cAttribute (acc.push (l, .other "init-declarator"))
    let acc := as.foldl cAttribute (cDeclarator acc d)
    match i with
    | some i => cInitializer acc i
    | none => acc

partial def cDeclaration (acc : Acc) (d : Declaration) : Acc :=
  let acc := acc.push (d.loc, .other "declaration")
  match d with
  | .mk _ ss is => is.foldl cInitDeclarator (ss.foldl cDeclSpec acc)
  | .staticAssert _ c _ => cExpr acc c

partial def cAsmOperand (acc : Acc) : AsmOperand → Acc
  | .mk l _ _ e => cExpr (acc.push (l, .other "asm operand")) e

partial def cAsmStmt (acc : Acc) : AsmStmt → Acc
  | .mk _ _ _ _ outs ins _ _ => ins.foldl cAsmOperand (outs.foldl cAsmOperand acc)

partial def cForInit (acc : Acc) : ForInit → Acc
  | .expr e => cExpr acc e
  | .decl d => cDeclaration acc d
  | ForInit.none => acc

partial def cBlockItem (acc : Acc) : BlockItem → Acc
  | .decl d => cDeclaration acc d
  | .stmt s => cStmt acc s (item := true)

partial def cStmt (acc : Acc) (s : Stmt) (item := false) : Acc :=
  let acc := acc.push (s.loc, if item then .item s else .stmt s)
  match s with
  | .labeled _ _ as s => cStmt (as.foldl cAttribute acc) s
  | .case _ e s => cStmt (cExpr acc e) s
  | .caseRange _ lo hi s => cStmt (cExpr (cExpr acc lo) hi) s
  | .default _ s | .withPragma _ _ s => cStmt acc s
  | .attributed _ as s => cStmt (as.foldl cAttribute acc) s
  | .compound _ is => is.foldl cBlockItem acc
  | .expr _ as e =>
    let acc := as.foldl cAttribute acc
    match e with
    | some e => cExpr acc e
    | none => acc
  | .if _ c t e =>
    let acc := cStmt (cExpr acc c) t
    match e with
    | some e => cStmt acc e
    | none => acc
  | .switch _ e b | .while _ e b => cStmt (cExpr acc e) b
  | .doWhile _ b c => cExpr (cStmt acc b) c
  | .for _ i c st b =>
    let acc := cForInit acc i
    let acc := match c with
      | some c => cExpr acc c
      | none => acc
    let acc := match st with
      | some st => cExpr acc st
      | none => acc
    cStmt acc b
  | .return _ e =>
    match e with
    | some e => cExpr acc e
    | none => acc
  | .asm a => cAsmStmt acc a
  | .computedGoto _ e => cExpr acc e
  | .goto .. | .continue _ | .break _ | .pragma .. => acc

end
end

def cExternalDecl (acc : Acc) (d : ExternalDecl) : Acc :=
  let acc := acc.push (d.loc, .externalDecl d)
  match d with
  | .decl d => cDeclaration false acc d
  | .func f =>
    let acc := f.specs.foldl (cDeclSpec false) acc
    let acc := cDeclarator false acc f.decl
    let acc := f.krDecls.foldl (cDeclaration false) acc
    cStmt false acc f.body
  | _ => acc

end Nodes

/-- Every node of the tree that has a location of its own, in pre-order. -/
def TranslationUnit.nodes (tu : TranslationUnit) : Array (Loc × NodeRef) :=
  tu.decls.foldl Nodes.cExternalDecl #[]

end LeanCFrontend.Syntax
