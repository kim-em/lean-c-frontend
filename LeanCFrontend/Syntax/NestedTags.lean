/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Syntax.Cst

/-!
# Tag bodies in nested positions

The positions of the tag bodies (`struct`, `union` or `enum` with `{`) that
the profile class `nested-tag-body` rejects (`docs/INTERFACE.md`,
*Elaboration profiles*): a stopgap for issues #344 and #347, where the
declarations of such a body are rolled back or elaborated out of source
order. A body is *nested* when it is anywhere inside

* the operand of `sizeof` or `_Alignof`/`__alignof__` (a type name or an
  expression), the type name of a cast or a compound literal, the operand
  of `typeof` (and `typeof_unqual`, `__typeof__`) or of `_Atomic(T)`, the
  operand of `_Alignas`;
* a `_Generic` selection (its controlling expression, its association type
  names and its association expressions);
* the arguments of the builtins whose arguments are not evaluated
  (`unevaluatedBuiltins`: `__builtin_constant_p`, `__builtin_choose_expr`,
  `__builtin_object_size`, ...) and the operands of `__builtin_va_arg`,
  `__builtin_offsetof` and `__builtin_types_compatible_p`;
* an array declarator's bound;
* an attribute's arguments;

or in a declaration's specifiers after an attribute or `_Alignas` whose
arguments are not only literals (`typedef __attribute__((aligned(N))) enum
{ N = 16 } T;`). Everything inside a nested position is nested, statement
expressions included. The scan is of the syntax tree alone, so it does not
change elaboration.
-/

namespace LeanCFrontend.Syntax

namespace NestedTags

abbrev Acc := Array SrcPos

/-- Whether an expression is made of literals and operators only, so that
its value cannot depend on the scope (an attribute argument such as
`aligned(16)`). -/
partial def literalOnly : Expr → Bool
  | .int .. | .float .. | .char .. | .string .. | .bool .. | .nullptr _ => true
  | .paren _ e | .unary _ _ e | .extension _ e => literalOnly e
  | .binary _ _ a b | .comma _ a b => literalOnly a && literalOnly b
  | .cond _ c t e => literalOnly c && literalOnly t && literalOnly e
  | _ => false

/-- Whether an attribute has arguments that are not only literals. -/
def attrHasNamedArgs : Attribute → Bool
  | .mk _ _ _ args _ =>
    match args with
    | .none => false
    | .exprs es => !es.all literalOnly
    -- An unknown C23 attribute's tokens, which the elaborator ignores.
    | .tokens _ => false

/-- The builtins whose arguments are not evaluated (or only typed), so
that they are elaborated apart from the program (`typedOnly`, #344) or
not at all. -/
def unevaluatedBuiltins : List String :=
  ["__builtin_constant_p", "__builtin_choose_expr", "__builtin_object_size",
   "__builtin_dynamic_object_size", "__builtin_classify_type", "__builtin_add_overflow_p",
   "__builtin_sub_overflow_p", "__builtin_mul_overflow_p"]

mutual

partial def cExpr (n : Bool) (acc : Acc) (e : Expr) : Acc :=
  match e with
  | .ident .. | .int .. | .float .. | .char .. | .string .. | .bool .. | .nullptr _
  | .labelAddr .. => acc
  | .paren _ e | .postInc _ e | .postDec _ e | .unary _ _ e | .extension _ e | .realImag _ _ e
  | .member _ e _ | .arrow _ e _ => cExpr n acc e
  | .sizeofExpr _ e | .alignofExpr _ e => cExpr true acc e
  | .generic _ c as =>
    as.foldl (fun acc (.mk _ t e) =>
      cExpr true (match t with | some t => cTypeName true acc t | none => acc) e) (cExpr true acc c)
  | .stmtExpr _ b => cStmt n acc b
  | .index _ a i => cExpr n (cExpr n acc a) i
  | .call _ f as =>
    let b := match f.unparen with
      | .ident _ name => unevaluatedBuiltins.contains name
      | _ => false
    as.foldl (cExpr (n || b)) (cExpr n acc f)
  | .compoundLit _ t is => is.foldl (cInitItem n) (cTypeName true acc t)
  | .sizeofType _ t | .alignofType _ _ t => cTypeName true acc t
  | .cast _ t e => cExpr n (cTypeName true acc t) e
  | .binary _ _ a b | .assign _ _ a b | .comma _ a b => cExpr n (cExpr n acc a) b
  | .cond _ c t e => cExpr n (cExpr n (cExpr n acc c) t) e
  | .vaArg _ ap t => cTypeName true (cExpr true acc ap) t
  | .offsetof _ t ds => ds.foldl (cDesignator true) (cTypeName true acc t)
  | .typesCompatible _ a b => cTypeName true (cTypeName true acc a) b

partial def cDesignator (n : Bool) (acc : Acc) : Designator → Acc
  | .field .. => acc
  | .index _ e => cExpr n acc e
  | .range _ lo hi => cExpr n (cExpr n acc lo) hi

partial def cInitItem (n : Bool) (acc : Acc) : InitItem → Acc
  | .mk ds i => cInitializer n (ds.foldl (cDesignator n) acc) i

partial def cInitializer (n : Bool) (acc : Acc) : Initializer → Acc
  | .expr e => cExpr n acc e
  | .list _ is => is.foldl (cInitItem n) acc

partial def cAttribute (acc : Acc) : Attribute → Acc
  | .mk _ _ _ args _ =>
    match args with
    | .exprs es => es.foldl (cExpr true) acc
    | _ => acc

partial def cTypeSpec (n : Bool) (acc : Acc) (t : TypeSpec) : Acc :=
  match t with
  | .struct l s@(.mk _ _ _ ms _ _) =>
    cStructSpec n (if n && ms.isSome then acc.push l.pos else acc) s
  | .enum l s@(.mk _ _ _ es _ _) =>
    cEnumSpec n (if n && es.isSome then acc.push l.pos else acc) s
  | .typeofExpr _ _ e => cExpr true acc e
  | .typeofType _ _ t | .atomic _ t => cTypeName true acc t
  | _ => acc

/-- A declaration's specifiers: those after an attribute or `_Alignas` with
arguments that are not only literals are nested. -/
partial def cDeclSpecs (n : Bool) (acc : Acc) (ss : Array DeclSpec) : Acc :=
  (ss.foldl (fun (acc, n) s =>
    match s with
    | .type t => (cTypeSpec n acc t, n)
    | .attr a => (cAttribute acc a, n || attrHasNamedArgs a)
    | .alignasType _ t => (cTypeName true acc t, true)
    | .alignasExpr _ e => (cExpr true acc e, n || !literalOnly e)
    | _ => (acc, n)) (acc, n)).1

partial def cStructSpec (n : Bool) (acc : Acc) : StructSpec → Acc
  | .mk _ as _ ms tr _ =>
    let acc := as.foldl cAttribute acc
    let acc := match ms with
      | some ms => ms.foldl (cStructMember n) acc
      | none => acc
    tr.foldl cAttribute acc

partial def cStructMember (n : Bool) (acc : Acc) : StructMember → Acc
  | .field _ ss ds => ds.foldl (cStructDeclarator n) (cDeclSpecs n acc ss)
  | .staticAssert _ c _ => cExpr n acc c
  | .pragma .. => acc

partial def cStructDeclarator (n : Bool) (acc : Acc) : StructDeclarator → Acc
  | .mk _ d w as =>
    let acc := match d with
      | some d => cDeclarator n acc d
      | none => acc
    let acc := match w with
      | some w => cExpr n acc w
      | none => acc
    as.foldl cAttribute acc

partial def cEnumSpec (n : Bool) (acc : Acc) : EnumSpec → Acc
  | .mk as _ u es tr _ =>
    let acc := as.foldl cAttribute acc
    let acc := match u with
      | some t => cTypeName n acc t
      | none => acc
    let acc := match es with
      | some es => es.foldl (fun acc (.mk _ _ as v) =>
          let acc := as.foldl cAttribute acc
          match v with
          | some v => cExpr n acc v
          | none => acc) acc
      | none => acc
    tr.foldl cAttribute acc

partial def cDeclarator (n : Bool) (acc : Acc) : Declarator → Acc
  | .mk ps d => cDirectDecl n (ps.foldl (fun acc (.mk _ _ as) => as.foldl cAttribute acc) acc) d

partial def cDirectDecl (n : Bool) (acc : Acc) : DirectDecl → Acc
  | .name _ _ as => as.foldl cAttribute acc
  | .abstract => acc
  | .paren _ as d => cDeclarator n (as.foldl cAttribute acc) d
  | .array _ d _ _ sz as =>
    let acc := cDirectDecl n acc d
    let acc := match sz with
      | .expr e => cExpr true acc e
      | _ => acc
    as.foldl cAttribute acc
  | .func _ d ps as =>
    let acc := cDirectDecl n acc d
    let acc := match ps with
      | .prototype ps _ => ps.foldl (cParamDecl n) acc
      | _ => acc
    as.foldl cAttribute acc

partial def cParamDecl (n : Bool) (acc : Acc) : ParamDecl → Acc
  | .mk _ ss d as => as.foldl cAttribute (cDeclarator n (cDeclSpecs n acc ss) d)

partial def cTypeName (n : Bool) (acc : Acc) : TypeName → Acc
  | .mk _ ss d => cDeclarator n (cDeclSpecs n acc ss) d

partial def cInitDeclarator (n : Bool) (acc : Acc) : InitDeclarator → Acc
  | .mk _ lead d _ as i =>
    let acc := lead.foldl cAttribute acc
    let acc := as.foldl cAttribute (cDeclarator n acc d)
    match i with
    | some i => cInitializer n acc i
    | none => acc

partial def cDeclaration (n : Bool) (acc : Acc) : Declaration → Acc
  | .mk _ ss is => is.foldl (cInitDeclarator n) (cDeclSpecs n acc ss)
  | .staticAssert _ c _ => cExpr n acc c

partial def cAsmOperand (n : Bool) (acc : Acc) : AsmOperand → Acc
  | .mk _ _ _ e => cExpr n acc e

partial def cStmt (n : Bool) (acc : Acc) (s : Stmt) : Acc :=
  match s with
  | .labeled _ _ as s => cStmt n (as.foldl cAttribute acc) s
  | .case _ e s => cStmt n (cExpr n acc e) s
  | .caseRange _ lo hi s => cStmt n (cExpr n (cExpr n acc lo) hi) s
  | .default _ s | .withPragma _ _ s => cStmt n acc s
  | .compound _ is => is.foldl (fun acc it =>
      match it with
      | .decl d => cDeclaration n acc d
      | .stmt s => cStmt n acc s) acc
  | .expr _ as e =>
    let acc := as.foldl cAttribute acc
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

/-- The positions (the `struct`, `union` or `enum` keyword) of the tag
bodies in nested positions in an external declaration, in source order
(`NestedTags`). -/
def ExternalDecl.nestedTagBodies : ExternalDecl → Array SrcPos
  | .decl d => NestedTags.cDeclaration false #[] d
  | .func f =>
    let acc := NestedTags.cDeclSpecs false #[] f.specs
    let acc := NestedTags.cDeclarator false acc f.decl
    let acc := f.krDecls.foldl (NestedTags.cDeclaration false) acc
    NestedTags.cStmt false acc f.body
  | _ => #[]

end LeanCFrontend.Syntax
