/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Syntax.Token

/-!
# The concrete syntax tree

The parser's output: the grammar of C17 (6.5–6.9) with the GNU extensions
and C23 additions this frontend accepts, before any typing. Typedef names
have been told apart from other identifiers (the parser has to), but
nothing else is resolved. Parentheses around expressions and declarators
are kept, as `Expr.paren` and `DirectDecl.paren`; alternative keyword
spellings are not kept.

Nodes carry a `Loc`: a position for diagnostics, and the node's first and
last tokens, as indices into the parser's token stream
(`Syntax.parseFull`). Nodes without a `Loc` of their own (a declarator, an
initialiser item, a block item) span the tokens of their parts; see the
`span` functions at the end. Locations never take part in equality, so two
trees are equal when they have the same syntax; the parser-level round trip
also erases `paren` nodes (`TranslationUnit.eraseParens`), since the
printer adds parentheses of its own.
-/

namespace LeanCFrontend.Syntax

/-- A source location annotation: the position diagnostics give for the
node (for an operator, the operator's position), and the node's first and
last tokens, indices into the parser's token stream, so that its tokens are
`first` to `last` inclusive. Its `BEq` instance ignores it all: locations
never take part in syntactic equality. -/
structure Loc where
  pos : SrcPos
  first : Nat := 0
  last : Nat := 0
  deriving Repr, Inhabited

instance : BEq Loc := ⟨fun _ _ => true⟩
instance : Hashable Loc := ⟨fun _ => 0⟩

inductive UnaryOp where
  | preInc | preDec | addrOf | deref | plus | neg | bitNot | lognot
  deriving DecidableEq, Repr, Inhabited, BEq

inductive BinaryOp where
  | mul | div | mod | add | sub | shl | shr | lt | gt | le | ge | eq | ne
  | bitAnd | bitXor | bitOr | logAnd | logOr
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Assignment operators; `none` is plain `=`. -/
abbrev AssignOp := Option BinaryOp

inductive StorageClass where
  | typedef | extern | static | threadLocal | auto | register | constexpr
  deriving DecidableEq, Repr, Inhabited, BEq

inductive TypeQual where
  | const | volatile | restrict | atomic
  deriving DecidableEq, Repr, Inhabited, BEq

inductive FuncSpec where
  | inline | noreturn
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The basic type-specifier keywords (C11 6.7.2). -/
inductive BaseTypeSpec where
  | void | char | short | int | long | float | double | signed | unsigned
  | bool | complex | imaginary | builtinVaList
  /-- `__int128`, and GCC's type names `__int128_t` and `__uint128_t`. -/
  | int128 | int128T | uint128T
  /-- Recognised only to be rejected: `_BitInt`, `_DecimalN`, `__auto_type`. -/
  | bitInt | decimalFloat | autoType
  deriving DecidableEq, Repr, Inhabited, BEq

inductive AsmQual where
  | volatile | inline | goto
  deriving DecidableEq, Repr, Inhabited, BEq

mutual

/-- An expression. -/
inductive Expr where
  | ident (loc : Loc) (name : String)
  | int (loc : Loc) (lit : IntLit)
  | float (loc : Loc) (lit : FloatLit)
  | char (loc : Loc) (lit : CharLit)
  /-- One or more adjacent string literals, concatenated. -/
  | string (loc : Loc) (lit : StrLit)
  /-- C23 `true` and `false`. -/
  | bool (loc : Loc) (value : Bool)
  /-- C23 `nullptr`. -/
  | nullptr (loc : Loc)
  | generic (loc : Loc) (ctrl : Expr) (assocs : Array GenericAssoc)
  /-- GNU statement expression `({ ... })`; the statement is compound. -/
  | stmtExpr (loc : Loc) (body : Stmt)
  | index (loc : Loc) (arr idx : Expr)
  | call (loc : Loc) (fn : Expr) (args : Array Expr)
  | member (loc : Loc) (obj : Expr) (field : String)
  | arrow (loc : Loc) (ptr : Expr) (field : String)
  | postInc (loc : Loc) (e : Expr)
  | postDec (loc : Loc) (e : Expr)
  /-- `braces`: the location of the braced list. -/
  | compoundLit (loc : Loc) (ty : TypeName) (init : Array InitItem) (braces : Loc)
  | unary (loc : Loc) (op : UnaryOp) (e : Expr)
  | sizeofExpr (loc : Loc) (e : Expr)
  | sizeofType (loc : Loc) (ty : TypeName)
  /-- `_Alignof(T)`; `gnu` for the `__alignof__` spelling. -/
  | alignofType (loc : Loc) (gnu : Bool) (ty : TypeName)
  /-- GNU `__alignof__ expr`. -/
  | alignofExpr (loc : Loc) (e : Expr)
  | cast (loc : Loc) (ty : TypeName) (e : Expr)
  | binary (loc : Loc) (op : BinaryOp) (lhs rhs : Expr)
  | cond (loc : Loc) (c t e : Expr)
  | assign (loc : Loc) (op : AssignOp) (lhs rhs : Expr)
  | comma (loc : Loc) (lhs rhs : Expr)
  | vaArg (loc : Loc) (ap : Expr) (ty : TypeName)
  | offsetof (loc : Loc) (ty : TypeName) (path : Array Designator)
  | typesCompatible (loc : Loc) (t1 t2 : TypeName)
  /-- GNU `__extension__ expr`. -/
  | extension (loc : Loc) (e : Expr)
  /-- GNU `__real__` and `__imag__`, kept only to be rejected. -/
  | realImag (loc : Loc) (imag : Bool) (e : Expr)
  /-- GNU `&&label`, the address of a label of the enclosing function
  (GCC manual, *Labels as Values*). -/
  | labelAddr (loc : Loc) (label : String)
  /-- A parenthesised expression `( e )`. It means `e`: the elaborator looks
  through it. -/
  | paren (loc : Loc) (e : Expr)

/-- A `_Generic` association; `none` is `default`. -/
inductive GenericAssoc where
  | mk (loc : Loc) (ty : Option TypeName) (e : Expr)

/-- A designator. For `__builtin_offsetof`, the first is always a field. -/
inductive Designator where
  | field (loc : Loc) (name : String)
  | index (loc : Loc) (e : Expr)
  /-- GNU `[lo ... hi]`. -/
  | range (loc : Loc) (lo hi : Expr)

/-- One element of an initializer list: designators, then the initializer. -/
inductive InitItem where
  | mk (designators : Array Designator) (init : Initializer)

inductive Initializer where
  | expr (e : Expr)
  /-- A braced list; C23 allows it to be empty. -/
  | list (loc : Loc) (items : Array InitItem)

/-- An attribute argument list. GNU attribute arguments are expressions;
arguments of unknown C23 attributes are kept as balanced token sequences. -/
inductive AttrArgs where
  | none
  | exprs (args : Array Expr)
  | tokens (toks : Array TokKind)

/-- One attribute: `prefix::name(args)`. GNU attributes have no prefix.
`std` is `true` for `[[...]]` and `false` for `__attribute__((...))`. -/
inductive Attribute where
  | mk (loc : Loc) (ns : Option String) (name : String) (args : AttrArgs) (std : Bool)

inductive TypeSpec where
  | base (loc : Loc) (s : BaseTypeSpec)
  | struct (loc : Loc) (spec : StructSpec)
  | enum (loc : Loc) (spec : EnumSpec)
  | typedefName (loc : Loc) (name : String)
  /-- `typeof(expr)`; `unqual` for `typeof_unqual`; `std` for the C23
  spellings `typeof` and `typeof_unqual`, not GCC's `__typeof__` (nor
  `typeof` in the GNU dialects before C23), which GCC types apart for a
  qualified function type (#384). -/
  | typeofExpr (loc : Loc) (unqual : Bool) (std : Bool) (e : Expr)
  | typeofType (loc : Loc) (unqual : Bool) (std : Bool) (ty : TypeName)
  /-- `_Atomic(T)`. -/
  | atomic (loc : Loc) (ty : TypeName)

inductive DeclSpec where
  | storage (loc : Loc) (s : StorageClass)
  | type (spec : TypeSpec)
  | qual (loc : Loc) (q : TypeQual)
  | func (loc : Loc) (f : FuncSpec)
  | alignasType (loc : Loc) (ty : TypeName)
  | alignasExpr (loc : Loc) (e : Expr)
  | attr (a : Attribute)

/-- `struct`/`union` specifier; `members = none` for a reference. `attrs`
are the attributes after the keyword, `trailing` those after the closing
brace (whose arguments see the enumerators declared in the members), and
`close` the closing brace (with `members`; the keyword otherwise). -/
inductive StructSpec where
  | mk (isUnion : Bool) (attrs : Array Attribute) (tag : Option String)
    (members : Option (Array StructMember)) (trailing : Array Attribute) (close : Loc)

inductive StructMember where
  | field (loc : Loc) (specs : Array DeclSpec) (decls : Array StructDeclarator)
  /-- `_Static_assert (cond, msg)`; `msg` with its location. -/
  | staticAssert (loc : Loc) (cond : Expr) (msg : Option (Loc × StrLit))
  /-- A `#pragma` line between member declarations, as GCC accepts (for
  example `#pragma GCC diagnostic push`, or `#pragma pack`, which the
  elaborator must not ignore). -/
  | pragma (loc : Loc) (text : String)

/-- A member declarator: optional declarator, optional bit-field width. -/
inductive StructDeclarator where
  | mk (loc : Loc) (decl : Option Declarator) (width : Option Expr) (attrs : Array Attribute)

/-- An enum specifier. `attrs` are the attributes after the keyword,
`trailing` those after the closing brace; both apply to the type. `close`
is the closing brace (with `enumerators`; the keyword otherwise). -/
inductive EnumSpec where
  | mk (attrs : Array Attribute) (tag : Option String) (underlying : Option TypeName)
    (enumerators : Option (Array Enumerator)) (trailing : Array Attribute) (close : Loc)

inductive Enumerator where
  | mk (loc : Loc) (name : String) (attrs : Array Attribute) (value : Option Expr)

/-- One `*` with its qualifiers and attributes. -/
inductive Pointer where
  | mk (loc : Loc) (quals : Array TypeQual) (attrs : Array Attribute)

/-- A declarator (C11 6.7.6); abstract when it has no name. -/
inductive Declarator where
  | mk (ptrs : Array Pointer) (direct : DirectDecl)

inductive DirectDecl where
  | name (loc : Loc) (name : String) (attrs : Array Attribute)
  /-- Nothing: the innermost part of an abstract declarator. -/
  | abstract
  /-- A parenthesised declarator; `loc` spans the parentheses. -/
  | paren (loc : Loc) (attrs : Array Attribute) (d : Declarator)
  | array (loc : Loc) (inner : DirectDecl) (quals : Array TypeQual) (isStatic : Bool)
    (size : ArraySize) (attrs : Array Attribute)
  | func (loc : Loc) (inner : DirectDecl) (params : Params) (attrs : Array Attribute)

inductive ArraySize where
  | none
  /-- `[*]`; `loc` is the `*`. -/
  | star (loc : Loc)
  | expr (e : Expr)

inductive Params where
  /-- A parameter type list, possibly with `, ...`. `(void)` is one
  parameter of type `void`. C23 `(...)` has no parameters. -/
  | prototype (params : Array ParamDecl) (variadic : Bool)
  /-- A K&R identifier list (non-empty). -/
  | identList (names : Array (Loc × String))
  /-- `()`, or GNU attributes alone in the parentheses (`attrs`:
  `int f (__attribute__((unused)));`), which GCC 14 takes as `()`, and
  ignores, typing their arguments (#548). -/
  | empty (attrs : Array Attribute)

/-- A parameter declaration. `attrs` are the GNU attributes after the
declarator (GCC accepts them there, as after an init-declarator). -/
inductive ParamDecl where
  | mk (loc : Loc) (specs : Array DeclSpec) (decl : Declarator) (attrs : Array Attribute)

inductive TypeName where
  | mk (loc : Loc) (specs : Array DeclSpec) (decl : Declarator)

/-- An init-declarator. `lead` are the attributes written before a
declarator other than the first (GCC applies them to it); `attrs` those
after the declarator and its `asm` label. -/
inductive InitDeclarator where
  | mk (loc : Loc) (lead : Array Attribute) (decl : Declarator) (asmLabel : Option (Loc × StrLit))
    (attrs : Array Attribute) (init : Option Initializer)

inductive Declaration where
  | mk (loc : Loc) (specs : Array DeclSpec) (inits : Array InitDeclarator)
  /-- `_Static_assert (cond, msg)`; `msg` with its location. -/
  | staticAssert (loc : Loc) (cond : Expr) (msg : Option (Loc × StrLit))

/-- A GNU `asm` operand: `[name] "constraint" (expr)`. -/
inductive AsmOperand where
  | mk (loc : Loc) (name : Option String) (constraint : StrLit) (e : Expr)

/-- A GNU `asm` statement. `extended` is false for basic `asm("...")`. -/
inductive AsmStmt where
  | mk (loc : Loc) (quals : Array AsmQual) (template : StrLit) (extended : Bool)
    (outputs inputs : Array AsmOperand) (clobbers : Array StrLit) (labels : Array String)

inductive ForInit where
  | none
  | expr (e : Expr)
  | decl (d : Declaration)

inductive BlockItem where
  | decl (d : Declaration)
  | stmt (s : Stmt)

inductive Stmt where
  /-- A labeled statement. `attrs` holds the label's attributes: C23
  `[[...]]` attributes, written before the label, then GNU attributes,
  written after the colon. -/
  | labeled (loc : Loc) (label : String) (attrs : Array Attribute) (s : Stmt)
  | case (loc : Loc) (e : Expr) (s : Stmt)
  /-- GNU `case lo ... hi:` -/
  | caseRange (loc : Loc) (lo hi : Expr) (s : Stmt)
  | default (loc : Loc) (s : Stmt)
  | compound (loc : Loc) (items : Array BlockItem)
  /-- An expression statement; `none` is the null statement. Attributes
  are those before it, such as `[[fallthrough]]` or
  `__attribute__((fallthrough))`. -/
  | expr (loc : Loc) (attrs : Array Attribute) (e : Option Expr)
  | if (loc : Loc) (c : Expr) (t : Stmt) (e : Option Stmt)
  | switch (loc : Loc) (e : Expr) (body : Stmt)
  | while (loc : Loc) (c : Expr) (body : Stmt)
  | doWhile (loc : Loc) (body : Stmt) (c : Expr)
  | for (loc : Loc) (init : ForInit) (c : Option Expr) (step : Option Expr) (body : Stmt)
  | goto (loc : Loc) (label : String)
  /-- GNU `goto *e;`, a computed goto (GCC manual, *Labels as Values*). -/
  | computedGoto (loc : Loc) (target : Expr)
  | continue (loc : Loc)
  | break (loc : Loc)
  | return (loc : Loc) (e : Option Expr)
  | asm (a : AsmStmt)
  /-- A `#pragma` line as a block item. -/
  | pragma (loc : Loc) (text : String)
  /-- A `#pragma` line before a sub-statement (the body of a selection or
  iteration statement, or of a label), as GCC accepts. It does not take
  the statement's place: it applies to `s`, as `#pragma GCC unroll` does. -/
  | withPragma (loc : Loc) (text : String) (s : Stmt)
  /-- C23 attributes before a statement other than a null, expression or
  labeled statement (`[[gnu::assume (n > 0)]] return n;`), which GCC 14
  ignores with a warning; kept for their arguments, which it types all the
  same when they are `assume`'s (#520). The statement is `s`. -/
  | attributed (loc : Loc) (attrs : Array Attribute) (s : Stmt)

end

deriving instance BEq for Expr, GenericAssoc, Designator, InitItem, Initializer, AttrArgs,
  Attribute, TypeSpec, DeclSpec, StructSpec, StructMember, StructDeclarator, EnumSpec,
  Enumerator, Pointer, Declarator, DirectDecl, ArraySize, Params, ParamDecl, TypeName,
  InitDeclarator, Declaration, AsmOperand, AsmStmt, ForInit, BlockItem, Stmt

instance : Inhabited Expr := ⟨.nullptr default⟩
instance : Inhabited Stmt := ⟨.break default⟩
instance : Inhabited DirectDecl := ⟨.abstract⟩
instance : Inhabited Declarator := ⟨.mk #[] .abstract⟩
instance : Inhabited TypeName := ⟨.mk default #[] default⟩
instance : Inhabited Initializer := ⟨.list default #[]⟩
instance : Inhabited Declaration := ⟨.mk default #[] #[]⟩
instance : Inhabited Params := ⟨.empty #[]⟩
instance : Inhabited StructSpec := ⟨.mk false #[] none none #[] default⟩
instance : Inhabited EnumSpec := ⟨.mk #[] none none none #[] default⟩
instance : Inhabited AsmStmt := ⟨.mk default #[] default false #[] #[] #[] #[]⟩
instance : Inhabited BlockItem := ⟨.stmt default⟩
instance : Inhabited TypeSpec := ⟨.base default .int⟩
instance : Inhabited DeclSpec := ⟨.type default⟩
instance : Inhabited Attribute := ⟨.mk default none "" .none false⟩
instance : Inhabited InitDeclarator := ⟨.mk default #[] default none #[] none⟩
instance : Inhabited ForInit := ⟨.none⟩
instance : Inhabited Designator := ⟨.field default ""⟩
instance : Inhabited InitItem := ⟨.mk #[] default⟩
instance : Inhabited ArraySize := ⟨.none⟩
instance : Inhabited StructMember := ⟨.field default #[] #[]⟩
instance : Inhabited AttrArgs := ⟨.none⟩

/-- A K&R or prototype function definition. -/
structure FunctionDef where
  loc : Loc
  specs : Array DeclSpec
  decl : Declarator
  /-- K&R parameter declarations, between the declarator and the body. -/
  krDecls : Array Declaration
  /-- Always a compound statement. -/
  body : Stmt
  deriving BEq

inductive ExternalDecl where
  | decl (d : Declaration)
  | func (f : FunctionDef)
  /-- File-scope basic `asm("...")`. -/
  | asm (loc : Loc) (template : StrLit)
  | pragma (loc : Loc) (text : String)
  /-- A stray `;` at file scope (accepted in GNU dialects). -/
  | empty (loc : Loc)
  deriving BEq, Inhabited

structure TranslationUnit where
  decls : Array ExternalDecl
  /-- The source regions written under `__extension__` (first and last
  token), where GNU extensions are accepted in every dialect. -/
  extRegions : Array (SrcPos × SrcPos) := #[]
  /-- The order of the unit's positions across files (`sectionsOf` of the
  tokens it was parsed from; `Ast.Program.sections`), so that the
  elaborator compares positions of different files, as for `extRegions`,
  also without the tokens (#402). -/
  sections : Array (String × Nat) := #[]
  deriving BEq

/-! ## Spans

Every node's first and last tokens: from its `Loc`, or, for a node
without one, from its parts. Parameter lists, array sizes, attribute
arguments and structure and enumeration bodies are parts of the declarator
or specifier they are in, and have no `Loc` of their own (but the `*` of
`[*]`, `DirectDecl.arrayStar?`); the brackets of an array size or
parameter list and a parameter list's `...` are found from the tokens
(`DirectDecl.suffix?`, `DirectDecl.ellipsis?`). -/

/-- The location from the first token of `a` to the last of `b`, at `a`'s
position. -/
def Loc.upTo (a b : Loc) : Loc := { a with last := b.last }

def Expr.loc : Expr → Loc
  | .ident l _ | .int l _ | .float l _ | .char l _ | .string l _ | .bool l _ | .nullptr l
  | .generic l _ _ | .stmtExpr l _ | .index l _ _ | .call l _ _ | .member l _ _ | .arrow l _ _
  | .postInc l _ | .postDec l _ | .compoundLit l .. | .unary l _ _ | .sizeofExpr l _
  | .sizeofType l _ | .alignofType l _ _ | .alignofExpr l _ | .cast l _ _ | .binary l _ _ _
  | .cond l _ _ _ | .assign l _ _ _ | .comma l _ _ | .vaArg l _ _ | .offsetof l _ _
  | .typesCompatible l _ _ | .extension l _ | .realImag l _ _ | .labelAddr l _ | .paren l _ => l

/-- The expression inside any parentheses. -/
def Expr.unparen : Expr → Expr
  | .paren _ e => e.unparen
  | e => e

/-- The string literal that `e` is, inside any parentheses and GNU
`__extension__`, for a string literal initialising a character array
(C11 6.7.9p14). GCC 14 accepts `char s[] = __extension__ "ab";` and
`char s[] = ("ab");` (with `-pedantic`, the parenthesised form is
diagnosed) as string initialisers (black-box tests, #440). -/
def Expr.initString? : Expr → Option (Loc × StrLit)
  | .string l lit => some (l, lit)
  | .paren _ e => e.initString?
  | .extension _ e => e.initString?
  | _ => none

/-- Whether the string literal that `e` is (`Expr.initString?`) is inside
parentheses, at any depth, `__extension__` between them or not: GCC 14's
`-pedantic` diagnoses such a string initialising a character array ("array
initialized from parenthesized string constant"), `__extension__`
notwithstanding (black-box tests, #349). -/
def Expr.initStringParen : Expr → Bool
  | .paren _ e => e.initString?.isSome
  | .extension _ e => e.initStringParen
  | _ => false

def GenericAssoc.loc : GenericAssoc → Loc
  | .mk l _ _ => l

def Designator.loc : Designator → Loc
  | .field l _ | .index l _ | .range l _ _ => l

def Initializer.loc : Initializer → Loc
  | .expr e => e.loc
  | .list l _ => l

/-- An initialiser item spans its designators and its initialiser. -/
def InitItem.loc : InitItem → Loc
  | .mk ds i => match ds[0]? with
    | some d => d.loc.upTo i.loc
    | none => i.loc

def Attribute.loc : Attribute → Loc
  | .mk l _ _ _ _ => l

/-- Whether the token `i` of `toks` is a pragma (lifted out of the stream
by the parser, `Syntax.parseFull`, so not part of the syntax around it). -/
@[inline] def isPragmaAt (toks : Array Token) (i : Nat) : Bool :=
  (toks[i]?.map (·.kind matches .pragma _)).getD false

/-- The first token at or after `i` that is not a pragma. -/
def nextSyntax (toks : Array Token) (i : Nat) : Nat := Id.run do
  let mut i := i
  while i < toks.size && isPragmaAt toks i do i := i + 1
  return i

/-- The last token at or before `i` that is not a pragma (`none`: none). -/
def prevSyntax? (toks : Array Token) (i : Nat) : Option Nat := Id.run do
  let mut i := i
  repeat
    if !isPragmaAt toks i then return some i
    if i == 0 then return none
    i := i - 1
  return none

/-- The parentheses of an attribute's arguments, from its `(` to its `)`;
none for an attribute without arguments. `toks` are the tokens that the
locations index (`Syntax.parseFull`); pragmas between them are skipped. -/
def Attribute.args? (toks : Array Token) : Attribute → Option Loc
  | .mk l ns _ args _ => do
    if args matches .none then none
    -- The name, or `prefix :: name`, then `(`.
    let mut o := nextSyntax toks (l.first + 1)
    if ns.isSome then o := nextSyntax toks (nextSyntax toks (o + 1) + 1)
    let t ← toks[o]?
    if !(t.kind == .punct .lparen) || !((toks[l.last]?.map (·.kind == .punct .rparen)).getD false) then
      none
    return { pos := t.pos, first := o, last := l.last }

/-- The specifier an attribute is written in: `__attribute__ ((` ... `))`
for a GNU attribute, `[[` ... `]]` for a standard one, from its first
token to its last (the other attributes of the specifier included).
Pragmas between them are skipped. It scans the specifier: the parser logs
every specifier once (`Syntax.ParseLog.specifiers`). -/
def Attribute.wrapper? (toks : Array Token) : Attribute → Option Loc
  | .mk l _ _ _ std => Id.run do
    let (op, cl) := if std then (Punct.lbracket, Punct.rbracket) else (Punct.lparen, Punct.rparen)
    let isP (i : Nat) (p : Punct) : Bool := (toks[i]?.map (·.kind == .punct p)).getD false
    let depthOf (k : TokKind) : Int := match k with
      | .punct .lparen | .punct .lbracket | .punct .lbrace => 1
      | .punct .rparen | .punct .rbracket | .punct .rbrace => -1
      | _ => 0
    let before (i : Nat) : Option Nat := if i == 0 then none else prevSyntax? toks (i - 1)
    -- Back to the opening delimiter at depth 0.
    let mut i := l.first
    let mut depth : Int := 0
    let mut start? : Option Nat := none
    while i > 0 do
      i := i - 1
      let some t := toks[i]? | return none
      let d := depthOf t.kind
      if d == 1 && depth == 0 then
        if !(t.kind == .punct op) then return none
        let some i1 := before i | return none
        if !isP i1 op then return none
        if std then start? := some i1
        else match before i1 with
          | some i2 => if (toks[i2]?.map (·.kind == .kw .attribute)).getD false then start? := some i2
                       else return none
          | none => return none
        break
      depth := depth - d
    let some start := start? | return none
    -- On to the closing delimiters.
    let mut j := l.last + 1
    depth := 0
    while j < toks.size do
      let k := toks[j]!.kind
      let d := depthOf k
      if d == -1 && depth == 0 then
        let j1 := nextSyntax toks (j + 1)
        if !(k == .punct cl) || !isP j1 cl then return none
        return some { pos := toks[start]!.pos, first := start, last := j1 }
      depth := depth + d
      j := j + 1
    return none

def TypeSpec.loc : TypeSpec → Loc
  | .base l _ | .struct l _ | .enum l _ | .typedefName l _ | .typeofExpr l _ _ _
  | .typeofType l _ _ _ | .atomic l _ => l

def DeclSpec.loc : DeclSpec → Loc
  | .storage l _ | .qual l _ | .func l _ | .alignasType l _ | .alignasExpr l _ => l
  | .type s => s.loc
  | .attr a => a.loc

def StructMember.loc : StructMember → Loc
  | .field l _ _ | .staticAssert l _ _ | .pragma l _ => l

def StructDeclarator.loc : StructDeclarator → Loc
  | .mk l _ _ _ => l

def Enumerator.loc : Enumerator → Loc
  | .mk l _ _ _ => l

def Pointer.loc : Pointer → Loc
  | .mk l _ _ => l

/-- A direct declarator's location; none for the empty abstract one. -/
def DirectDecl.loc? : DirectDecl → Option Loc
  | .name l _ _ | .paren l _ _ | .array l _ _ _ _ _ | .func l _ _ _ => some l
  | .abstract => none

/-- The suffix of an array or function declarator, from its `[` or `(` to
the matching `]` or `)`: the span of its array size or parameter list.
`toks` are the tokens that the locations index (`Syntax.parseFull`). -/
def DirectDecl.suffix? (toks : Array Token) : DirectDecl → Option Loc
  | .array l inner .. | .func l inner .. => Id.run do
    let o := match inner.loc? with
      | some il => il.last + 1
      | none => l.first
    let some t := toks[o]? | return none
    let mut depth := 0
    for i in [o:min (l.last + 1) toks.size] do
      match toks[i]!.kind with
      | .punct .lparen | .punct .lbracket => depth := depth + 1
      | .punct .rparen | .punct .rbracket =>
        depth := depth - 1
        if depth == 0 then return some { pos := t.pos, first := o, last := i }
      | _ => pure ()
    return none
  | _ => none

/-- The `*` of an array declarator `[*]`. -/
def DirectDecl.arrayStar? (_toks : Array Token) (d : DirectDecl) : Option Loc :=
  match d with
  | .array _ _ _ _ (.star l) _ => some l
  | _ => none

/-- The `...` of a variadic function declarator (C23 `(...)`, or after the
parameters). -/
def DirectDecl.ellipsis? (toks : Array Token) (d : DirectDecl) : Option Loc :=
  match d with
  | .func _ _ (.prototype _ true) _ => (d.suffix? toks).bind fun l =>
    toks[l.last - 1]?.map fun t => { pos := t.pos, first := l.last - 1, last := l.last - 1 }
  | _ => none

/-- A declarator spans its pointers and its direct declarator; none for an
empty abstract declarator. -/
def Declarator.loc? : Declarator → Option Loc
  | .mk ptrs d => match ptrs[0]?, d.loc? with
    | some p, some l => some (p.loc.upTo l)
    | some p, none => some (p.loc.upTo ((ptrs[ptrs.size - 1]?.getD p).loc))
    | none, l => l

def ParamDecl.loc : ParamDecl → Loc
  | .mk l _ _ _ => l

def TypeName.loc : TypeName → Loc
  | .mk l _ _ => l

def InitDeclarator.loc : InitDeclarator → Loc
  | .mk l _ _ _ _ _ => l

def Declaration.loc : Declaration → Loc
  | .mk l _ _ | .staticAssert l _ _ => l

def AsmOperand.loc : AsmOperand → Loc
  | .mk l _ _ _ => l

def AsmStmt.loc : AsmStmt → Loc
  | .mk l _ _ _ _ _ _ _ => l

def Stmt.loc : Stmt → Loc
  | .labeled l _ _ _ | .case l _ _ | .caseRange l _ _ _ | .default l _ | .compound l _
  | .expr l _ _ | .if l _ _ _ | .switch l _ _ | .while l _ _ | .doWhile l _ _
  | .for l _ _ _ _ | .goto l _ | .computedGoto l _ | .continue l | .break l | .return l _ | .pragma l _
  | .withPragma l _ _ | .attributed l _ _ => l
  | .asm a => a.loc

def BlockItem.loc : BlockItem → Loc
  | .decl d => d.loc
  | .stmt s => s.loc

def ForInit.loc? : ForInit → Option Loc
  | ForInit.none => Option.none
  | ForInit.expr e => some e.loc
  | ForInit.decl d => some d.loc

def ExternalDecl.loc : ExternalDecl → Loc
  | .decl d => d.loc
  | .func f => f.loc
  | .asm l _ | .pragma l _ | .empty l => l

/-- The node, starting at the token `first` (a prefix such as
`__extension__` before it); its position, for diagnostics, is unchanged. -/
def Declaration.startAt (first : Nat) : Declaration → Declaration
  | .mk l s i => .mk { l with first } s i
  | .staticAssert l c m => .staticAssert { l with first } c m

@[inherit_doc Declaration.startAt]
def StructMember.startAt (first : Nat) : StructMember → StructMember
  | .field l s d => .field { l with first } s d
  | .staticAssert l c m => .staticAssert { l with first } c m
  | .pragma l t => .pragma { l with first } t

@[inherit_doc Declaration.startAt]
def ExternalDecl.startAt (first : Nat) : ExternalDecl → ExternalDecl
  | .decl d => .decl (d.startAt first)
  | .func f => .func { f with loc := { f.loc with first } }
  | .asm l t => .asm { l with first } t
  | .pragma l t => .pragma { l with first } t
  | .empty l => .empty { l with first }

end LeanCFrontend.Syntax
