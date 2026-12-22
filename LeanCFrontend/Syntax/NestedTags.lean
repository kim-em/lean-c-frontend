/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Syntax.Cst
import LeanCFrontend.Syntax.Nodes
import LeanCFrontend.Profile

/-!
# Tag bodies the elaborator declares out of source order

What the stopgap profile class `nested-tag-body` rejects
(`docs/INTERFACE.md`, *Elaboration profiles*; issue #347): the places where
the elaborator still declares a tag body's declarations (`struct`, `union`
or `enum` with `{`) out of source order or not at all.

A scan of the syntax tree (`ExternalDecl.stopgapUses`) finds a tag body
anywhere inside

* the arguments of the `__atomic_*` and `__c11_atomic_*` builtins (the
  memory order is elaborated before the value);
* the operands of `__builtin_va_start` after the first, which C23 discards
  (with their declarations; there a named tag reference is rejected too).

Everything inside such a position counts, statement expressions included.
The scan changes nothing else.

Since #347 the elaborator types the sizes of adjacent array dimensions,
the arguments of `aligned` attributes and the initialisers of arrays of
unknown size in source order, with the array in scope in its own
initialiser, so those positions are no longer rejected, and the sibling
class `array-self-init` rejects nothing (it is kept, as a class that
parses, for consumers' flags).
-/

namespace LeanCFrontend.Syntax

namespace NestedTags

/-- A use that a stopgap class rejects, with its class. -/
abbrev Acc := Array (SrcPos × ProfileFeature)

/-- Where the walk is: in a position whose tag bodies the elaborator
declares out of order (`nested`), and in one whose declarations it drops
(`discarded`, where a named tag reference, which may declare the tag, is
rejected too). -/
structure Ctx where
  nested : Bool := false
  discarded : Bool := false

/-- The context inside a nested position. -/
def Ctx.nest (n : Ctx) : Ctx := { n with nested := true }

/-- Whether a tag specifier is rejected here. -/
def Ctx.reject (n : Ctx) (tag : Option String) (body : Bool) : Bool :=
  (n.nested && body) || (n.discarded && (body || tag.isSome))

/-- Whether a call's arguments are in a nested position: those of the
atomic builtins. -/
def atomicCallee (name : String) : Bool :=
  name.startsWith "__atomic_" || name.startsWith "__c11_atomic_"

mutual

partial def cExpr (n : Ctx) (acc : Acc) (e : Expr) : Acc :=
  match e with
  | .ident .. | .int .. | .float .. | .char .. | .string .. | .bool .. | .nullptr _
  | .labelAddr .. => acc
  | .paren _ e | .postInc _ e | .postDec _ e | .unary _ _ e | .extension _ e | .realImag _ _ e
  | .member _ e _ | .arrow _ e _ | .sizeofExpr _ e | .alignofExpr _ e => cExpr n acc e
  | .generic _ c as =>
    as.foldl (fun acc (.mk _ t e) =>
      cExpr n (match t with | some t => cTypeName n acc t | none => acc) e) (cExpr n acc c)
  | .stmtExpr _ b => cStmt n acc b
  | .index _ a i => cExpr n (cExpr n acc a) i
  | .call _ f as =>
    let callee := match f.unparen with
      | .ident _ name => name
      | _ => ""
    let acc := cExpr n acc f
    if atomicCallee callee then as.foldl (cExpr n.nest) acc
    else if callee == "__builtin_va_start" then
      -- (C23 discards every operand after the first.)
      (as.toList.zipIdx.foldl (fun acc (a, i) =>
        cExpr (if i == 0 then n else { n with discarded := true }) acc a) acc)
    else as.foldl (cExpr n) acc
  | .compoundLit _ t is _ => is.foldl (cInitItem n) (cTypeName n acc t)
  | .sizeofType _ t | .alignofType _ _ t => cTypeName n acc t
  | .cast _ t e => cExpr n (cTypeName n acc t) e
  | .binary _ _ a b | .assign _ _ a b | .comma _ a b => cExpr n (cExpr n acc a) b
  | .cond _ c t e => cExpr n (cExpr n (cExpr n acc c) t) e
  | .vaArg _ ap t => cTypeName n (cExpr n acc ap) t
  | .offsetof _ t ds => ds.foldl (cDesignator n) (cTypeName n acc t)
  | .typesCompatible _ a b => cTypeName n (cTypeName n acc a) b

partial def cDesignator (n : Ctx) (acc : Acc) : Designator → Acc
  | .field .. => acc
  | .index _ e => cExpr n acc e
  | .range _ lo hi => cExpr n (cExpr n acc lo) hi

partial def cInitItem (n : Ctx) (acc : Acc) : InitItem → Acc
  | .mk ds i => cInitializer n (ds.foldl (cDesignator n) acc) i

partial def cInitializer (n : Ctx) (acc : Acc) : Initializer → Acc
  | .expr e => cExpr n acc e
  | .list _ is => is.foldl (cInitItem n) acc

partial def cAttribute (n : Ctx) (acc : Acc) (a : Attribute) : Acc :=
  match a with
  | .mk _ _ _ (.exprs es) _ => es.foldl (cExpr n) acc
  | _ => acc

partial def cTypeSpec (n : Ctx) (acc : Acc) (t : TypeSpec) : Acc :=
  match t with
  | .struct l s@(.mk _ _ tag ms _ _) =>
    cStructSpec n (if n.reject tag ms.isSome then acc.push (l.pos, .nestedTagBody) else acc) s
  | .enum l s@(.mk _ tag _ es _ _) =>
    cEnumSpec n (if n.reject tag es.isSome then acc.push (l.pos, .nestedTagBody) else acc) s
  | .typeofExpr _ _ _ e => cExpr n acc e
  | .typeofType _ _ _ t | .atomic _ t => cTypeName n acc t
  | _ => acc

/-- A declaration's specifiers. -/
partial def cDeclSpecs (n : Ctx) (acc : Acc) (ss : Array DeclSpec) : Acc :=
  ss.foldl (fun acc s =>
    match s with
    | .type t => cTypeSpec n acc t
    | .attr a => cAttribute n acc a
    | .alignasType _ t => cTypeName n acc t
    | .alignasExpr _ e => cExpr n acc e
    | _ => acc) acc

partial def cStructSpec (n : Ctx) (acc : Acc) : StructSpec → Acc
  | .mk _ as _ ms tr _ =>
    let acc := as.foldl (cAttribute n) acc
    let acc := match ms with
      | some ms => ms.foldl (cStructMember n) acc
      | none => acc
    tr.foldl (cAttribute n) acc

partial def cStructMember (n : Ctx) (acc : Acc) : StructMember → Acc
  | .field _ ss ds => ds.foldl (cStructDeclarator n) (cDeclSpecs n acc ss)
  | .staticAssert _ c _ => cExpr n acc c
  | .pragma .. => acc

partial def cStructDeclarator (n : Ctx) (acc : Acc) : StructDeclarator → Acc
  | .mk _ d w as =>
    let acc := match d with
      | some d => cDeclarator n acc d
      | none => acc
    let acc := match w with
      | some w => cExpr n acc w
      | none => acc
    as.foldl (cAttribute n) acc

partial def cEnumSpec (n : Ctx) (acc : Acc) : EnumSpec → Acc
  | .mk as _ u es tr _ =>
    let acc := as.foldl (cAttribute n) acc
    let acc := match u with
      | some t => cTypeName n acc t
      | none => acc
    let acc := match es with
      | some es => es.foldl (fun acc (.mk _ _ as v) =>
          let acc := as.foldl (cAttribute n) acc
          match v with
          | some v => cExpr n acc v
          | none => acc) acc
      | none => acc
    tr.foldl (cAttribute n) acc

partial def cDeclarator (n : Ctx) (acc : Acc) : Declarator → Acc
  | .mk ps d => cDirectDecl n (ps.foldl (fun acc (.mk _ _ as) => as.foldl (cAttribute n) acc) acc) d

partial def cDirectDecl (n : Ctx) (acc : Acc) (d : DirectDecl) : Acc :=
  match d with
  | .name _ _ as => as.foldl (cAttribute n) acc
  | .abstract => acc
  | .paren _ as d => cDeclarator n (as.foldl (cAttribute n) acc) d
  | .array _ d _ _ sz as =>
    let acc := cDirectDecl n acc d
    let acc := match sz with
      | .expr e => cExpr n acc e
      | _ => acc
    as.foldl (cAttribute n) acc
  | .func _ d ps as =>
    let acc := cDirectDecl n acc d
    let acc := match ps with
      | .prototype ps _ => ps.foldl (cParamDecl n) acc
      | _ => acc
    as.foldl (cAttribute n) acc

partial def cParamDecl (n : Ctx) (acc : Acc) : ParamDecl → Acc
  | .mk _ ss d as => as.foldl (cAttribute n) (cDeclarator n (cDeclSpecs n acc ss) d)

partial def cTypeName (n : Ctx) (acc : Acc) : TypeName → Acc
  | .mk _ ss d => cDeclarator n (cDeclSpecs n acc ss) d

partial def cInitDeclarator (n : Ctx) (acc : Acc) : InitDeclarator → Acc
  | .mk _ lead d _ as i =>
    let acc := lead.foldl (cAttribute n) acc
    let acc := as.foldl (cAttribute n) (cDeclarator n acc d)
    match i with
    | some i => cInitializer n acc i
    | none => acc

partial def cDeclaration (n : Ctx) (acc : Acc) : Declaration → Acc
  | .mk _ ss is => is.foldl (cInitDeclarator n) (cDeclSpecs n acc ss)
  | .staticAssert _ c _ => cExpr n acc c

partial def cAsmOperand (n : Ctx) (acc : Acc) : AsmOperand → Acc
  | .mk _ _ _ e => cExpr n acc e

partial def cStmt (n : Ctx) (acc : Acc) (s : Stmt) : Acc :=
  match s with
  | .labeled _ _ as s => cStmt n (as.foldl (cAttribute n) acc) s
  | .case _ e s => cStmt n (cExpr n acc e) s
  | .caseRange _ lo hi s => cStmt n (cExpr n (cExpr n acc lo) hi) s
  | .default _ s | .withPragma _ _ s => cStmt n acc s
  | .attributed _ as s => cStmt n (as.foldl (cAttribute n) acc) s
  | .compound _ is => is.foldl (fun acc it =>
      match it with
      | .decl d => cDeclaration n acc d
      | .stmt s => cStmt n acc s) acc
  | .expr _ as e =>
    let acc := as.foldl (cAttribute n) acc
    match e with
    | some e => cExpr n acc e
    | none => acc
  | .if _ c t e =>
    let acc := cStmt n (cExpr n acc c) t
    match e with
    | some e => cStmt n acc e
    | none => acc
  | .switch _ e b | .while _ e b => cStmt n (cExpr n acc e) b
  | .doWhile _ b c => cExpr n (cStmt n acc b) c
  | .for _ i c st b =>
    let acc := match i with
      | .expr e => cExpr n acc e
      | .decl d => cDeclaration n acc d
      | .none => acc
    let acc := match c with
      | some c => cExpr n acc c
      | none => acc
    let acc := match st with
      | some st => cExpr n acc st
      | none => acc
    cStmt n acc b
  | .return _ e =>
    match e with
    | some e => cExpr n acc e
    | none => acc
  | .asm (.mk _ _ _ _ outs ins _ _) => ins.foldl (cAsmOperand n) (outs.foldl (cAsmOperand n) acc)
  | .computedGoto _ e => cExpr n acc e
  | .goto .. | .continue _ | .break _ | .pragma .. => acc

end

end NestedTags

/-- The uses in an external declaration that `nested-tag-body` rejects,
found in the syntax tree (`NestedTags`): at each tag specifier's `struct`,
`union` or `enum` keyword. -/
def ExternalDecl.stopgapUses : ExternalDecl → Array (SrcPos × ProfileFeature)
  | .decl d => NestedTags.cDeclaration {} #[] d
  | .func f =>
    let acc := NestedTags.cDeclSpecs {} #[] f.specs
    let acc := NestedTags.cDeclarator {} acc f.decl
    let acc := f.krDecls.foldl (NestedTags.cDeclaration {}) acc
    NestedTags.cStmt {} acc f.body
  | _ => #[]

end LeanCFrontend.Syntax
