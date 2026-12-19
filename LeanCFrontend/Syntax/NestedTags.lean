/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Syntax.Cst
import LeanCFrontend.Syntax.Nodes
import LeanCFrontend.Profile

/-!
# Tag bodies in nested positions

The positions of the tag bodies (`struct`, `union` or `enum` with `{`) that
the profile class `nested-tag-body` rejects (`docs/INTERFACE.md`,
*Elaboration profiles*): a stopgap for issues #344 and #347, where the
declarations of such a body are rolled back or elaborated out of source
order. A body is *nested* when it is anywhere inside

* the operand of `sizeof` or `_Alignof`/`__alignof__` (a type name or an
  expression), the type name of a cast, the operand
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
* the braced initialiser of an array of inferred length (`a[] = { ... }`,
  `(int[]){ ... }`), whose length the elaborator finds first;

or in a declaration's specifiers after an attribute or `_Alignas` whose
arguments are not only literals (`typedef __attribute__((aligned(N))) enum
{ N = 16 } T;`). A compound literal's type name is a nested position only
inside one of these (`(__typeof__((union { int i; }){0}))`, or
`int a[] = { (enum { N = 2 }){0}, [N] = 9 };`); elsewhere it is elaborated
in source order, so musl's `((union { float f; uint32_t i; }){x}).i` is
accepted. Everything inside a nested position is nested, statement
expressions included. In a `_Generic` association's expression and the
arguments of those builtins, whose declarations the elaborator rolls back, a named tag
reference without a body (`struct S *`) is rejected too: it declares the
tag when none is visible (C11 6.7.2.3p8).

The same walk finds what the sibling class `array-self-init` rejects: an
array of inferred length (`a[]`) whose initialiser names the identifier
being declared (#347). The scan is of the syntax tree alone, so it does not
change elaboration.
-/

namespace LeanCFrontend.Syntax

namespace NestedTags

/-- A use that a stopgap class rejects, with its class: `nestedTagBody` or
`arraySelfInit`. -/
abbrev Acc := Array (SrcPos × ProfileFeature)

/-- Where the walk is: in a nested position (`nested`), and in one whose
declarations the elaborator rolls back (`rollback`: a `_Generic`
association's expression, the argument of an `unevaluatedBuiltins` call). -/
structure Ctx where
  nested : Bool := false
  rollback : Bool := false
  /-- In the braced initialiser of an array whose length it gives, whose
  length the elaborator finds before elaborating it (#347). -/
  inferredInit : Bool := false

/-- Whether a tag specifier is rejected here: a body in a nested position,
and also a named reference in a position whose declarations are rolled
back (it declares the tag when none is visible, C11 6.7.2.3p8). -/
def Ctx.reject (n : Ctx) (tag : Option String) (body : Bool) : Bool :=
  (n.nested && body) || (n.rollback && tag.isSome)

/-- The context inside a nested position. -/
def Ctx.nest (n : Ctx) : Ctx := { n with nested := true }

/-- The context inside a position whose declarations are rolled back. -/
def Ctx.roll (n : Ctx) : Ctx := { n with nested := true, rollback := true }

/-- The context of a compound literal's type name: nested only when the
literal is in a nested position or in the braced initialiser of an array of
inferred length (elsewhere it is elaborated in source order). -/
def Ctx.literalType (n : Ctx) : Ctx := if n.inferredInit then n.nest else n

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

/-- The name (with its location) that a declarator declares when it
declares an array whose length the initialiser gives (`a[]`, `a[][3]`,
`*a[]`): the array derivation next to the name has no size. -/
def inferredArrayName? : Declarator → Option (Loc × String)
  | .mk _ d => go d
where
  go : DirectDecl → Option (Loc × String)
    | .array _ (.name l x _) _ _ .none _ => some (l, x)
    | .array _ d _ _ _ _ => go d
    | _ => none

/-- Whether a type name is an array of inferred length (`int[]`, `int[][2]`,
as written), as in a compound literal whose initialiser gives its length. -/
def inferredArrayType : TypeName → Bool
  | .mk _ _ (.mk _ d) => go d
where
  go : DirectDecl → Bool
    | .array _ .abstract _ _ .none _ => true
    | .array _ d _ _ _ _ => go d
    | _ => false

/-- Whether an initialiser names the identifier `x` anywhere (in `sizeof`
too; a member designator does not count). -/
def mentions (x : String) (i : Initializer) : Bool :=
  (Nodes.cInitializer #[] i).any fun
    | (_, .expr (.ident _ y)) => y == x
    | _ => false

mutual

partial def cExpr (n : Ctx) (acc : Acc) (e : Expr) : Acc :=
  match e with
  | .ident .. | .int .. | .float .. | .char .. | .string .. | .bool .. | .nullptr _
  | .labelAddr .. => acc
  | .paren _ e | .postInc _ e | .postDec _ e | .unary _ _ e | .extension _ e | .realImag _ _ e
  | .member _ e _ | .arrow _ e _ => cExpr n acc e
  | .sizeofExpr _ e | .alignofExpr _ e => cExpr n.nest acc e
  | .generic _ c as =>
    as.foldl (fun acc (.mk _ t e) =>
      cExpr n.roll (match t with | some t => cTypeName n.nest acc t | none => acc) e) (cExpr n.nest acc c)
  | .stmtExpr _ b => cStmt n acc b
  | .index _ a i => cExpr n (cExpr n acc a) i
  | .call _ f as =>
    let b := match f.unparen with
      | .ident _ name => unevaluatedBuiltins.contains name
      | _ => false
    as.foldl (cExpr (if b then n.roll else n)) (cExpr n acc f)
  | .compoundLit _ t is _ =>
    let ni := if inferredArrayType t then { n with inferredInit := true } else n
    is.foldl (cInitItem ni) (cTypeName n.literalType acc t)
  | .sizeofType _ t | .alignofType _ _ t => cTypeName n.nest acc t
  | .cast _ t e => cExpr n (cTypeName n.nest acc t) e
  | .binary _ _ a b | .assign _ _ a b | .comma _ a b => cExpr n (cExpr n acc a) b
  | .cond _ c t e => cExpr n (cExpr n (cExpr n acc c) t) e
  | .vaArg _ ap t => cTypeName n.nest (cExpr n.nest acc ap) t
  | .offsetof _ t ds => ds.foldl (cDesignator n.nest) (cTypeName n.nest acc t)
  | .typesCompatible _ a b => cTypeName n.nest (cTypeName n.nest acc a) b

partial def cDesignator (n : Ctx) (acc : Acc) : Designator → Acc
  | .field .. => acc
  | .index _ e => cExpr n acc e
  | .range _ lo hi => cExpr n (cExpr n acc lo) hi

partial def cInitItem (n : Ctx) (acc : Acc) : InitItem → Acc
  | .mk ds i => cInitializer n (ds.foldl (cDesignator n) acc) i

partial def cInitializer (n : Ctx) (acc : Acc) : Initializer → Acc
  | .expr e => cExpr n acc e
  | .list _ is => is.foldl (cInitItem n) acc

partial def cAttribute (n : Ctx) (acc : Acc) : Attribute → Acc
  | .mk _ _ _ args _ =>
    match args with
    | .exprs es => es.foldl (cExpr n.nest) acc
    | _ => acc

partial def cTypeSpec (n : Ctx) (acc : Acc) (t : TypeSpec) : Acc :=
  match t with
  | .struct l s@(.mk _ _ tag ms _ _) =>
    cStructSpec n (if n.reject tag ms.isSome then acc.push (l.pos, .nestedTagBody) else acc) s
  | .enum l s@(.mk _ tag _ es _ _) =>
    cEnumSpec n (if n.reject tag es.isSome then acc.push (l.pos, .nestedTagBody) else acc) s
  | .typeofExpr _ _ e => cExpr n.nest acc e
  | .typeofType _ _ t | .atomic _ t => cTypeName n.nest acc t
  | _ => acc

/-- A declaration's specifiers: those after an attribute or `_Alignas` with
arguments that are not only literals are nested. -/
partial def cDeclSpecs (n : Ctx) (acc : Acc) (ss : Array DeclSpec) : Acc :=
  (ss.foldl (fun (acc, n) s =>
    match s with
    | .type t => (cTypeSpec n acc t, n)
    | .attr a => (cAttribute n acc a, if attrHasNamedArgs a then n.nest else n)
    | .alignasType _ t => (cTypeName n.nest acc t, n.nest)
    | .alignasExpr _ e => (cExpr n.nest acc e, if literalOnly e then n else n.nest)
    | _ => (acc, n)) (acc, n)).1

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

partial def cDirectDecl (n : Ctx) (acc : Acc) : DirectDecl → Acc
  | .name _ _ as => as.foldl (cAttribute n) acc
  | .abstract => acc
  | .paren _ as d => cDeclarator n (as.foldl (cAttribute n) acc) d
  | .array _ d _ _ sz as =>
    let acc := cDirectDecl n acc d
    let acc := match sz with
      | .expr e => cExpr n.nest acc e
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
    let acc := match i, inferredArrayName? d with
      | some i, some (l, name) => if mentions name i then acc.push (l.pos, .arraySelfInit) else acc
      | _, _ => acc
    let acc := lead.foldl (cAttribute n) acc
    let acc := as.foldl (cAttribute n) (cDeclarator n acc d)
    match i with
    | some i@(.list ..) =>
      cInitializer (if (inferredArrayName? d).isSome then { n with inferredInit := true } else n) acc i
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

/-- The uses in an external declaration that the stopgap classes reject
(`NestedTags`), each with its class: the tag specifiers in nested positions
(at their `struct`, `union` or `enum` keyword; `nestedTagBody`) and the
arrays of inferred length whose initialiser names them (at their name;
`arraySelfInit`). -/
def ExternalDecl.stopgapUses : ExternalDecl → Array (SrcPos × ProfileFeature)
  | .decl d => NestedTags.cDeclaration {} #[] d
  | .func f =>
    let acc := NestedTags.cDeclSpecs {} #[] f.specs
    let acc := NestedTags.cDeclarator {} acc f.decl
    let acc := f.krDecls.foldl (NestedTags.cDeclaration {}) acc
    NestedTags.cStmt {} acc f.body
  | _ => #[]

end LeanCFrontend.Syntax
