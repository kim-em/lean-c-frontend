/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Syntax.Print
import LeanCFrontend.TypedSource.Traverse

/-!
# The coverage check of the typed source tree

Whether the typed source tree keeps the program's constructs as written
(PLAN.md, *Staged elaboration*), checked against the syntax tree it was
typed from (`--emit=typed-coverage`, a test aid, issue #514).

Every expression of the syntax tree (`Syntax.Expr`), wherever it is written
(in a function body, an initialiser, a declarator's array size, a
`typeof`, an attribute's argument, a `_Static_assert`, an enumerator,
a bit-field width, an `asm` operand), must have a node of the tree with
exactly its span and of a kind that the construct types to (`accepts`): a
parenthesised expression a `paren` node (or one pair of a run of them), a
unary `+` a `plus` node, an identifier a `var`, an `enumConst` or a
`folded` read, and so on. A node of an enclosing construct does not
count, nor does an implicit conversion (`conv` without `fromCast`), which
takes the span of its operand: so a construct that typing drops, or
replaces by the conversion of its operand, is found, even where the
enclosing expression is kept. A braced initialiser must have an `Init` list
(or empty braces) with its span, the `*` of a `[*]` declarator a
`WrittenPart.star`, a `_Static_assert` message and a string argument of
an attribute a `WrittenPart.text`, and an identifier argument of
`mode` or `malloc` a `WrittenPart.attrName`.

The callee of a builtin call (`__builtin_expect`, `__atomic_load_n`) is
implied by the call's node, which names the builtin (`builtinCall`,
`builtin`, the atomic nodes): the identifier is not checked, but
parentheses around it are.

Each typedef name written in a type name inside an expression (a cast, a
compound literal, `sizeof`, `_Alignof`, `va_arg`, `offsetof`, a generic
association, `__builtin_types_compatible_p`) must be the `written` name of
a type the node of that expression holds (its type, or the type operand),
at any depth; one written in a declaration must be the written name of
some type of the tree (types of declarations have no spans). One written
under `_Atomic` (`_Atomic (T)`, or `_Atomic T` with the qualifier) must be a
written name of the type `_Atomic` makes atomic, which the atomic type's
base does not keep (`WrittenPart.atomicBase`, at the span of the specifier
or of the qualifier, which must be there; #518). One of a declarator whose
type `mode` attributes replace may be a written name of the type they
replace (`WrittenPart.modeBase`, at the last of them), and one of a sole
`void` parameter, `(V)`, must be one of its `WrittenPart.voidParam` (#518).

What the check leaves out, each counted by kind in the report
(`Report.excluded`): the arguments of attributes whose arguments are not
expressions of the program (`format (printf, 1, 2)`, `nonnull (1)`,
`access (read_only, 1)`, `cleanup`'s, which typing refuses), and
statements, declarators and specifiers, which have no spans of their own:
their keywords and punctuation are implied by the node (a `Stmt`, a type)
they give.
-/

namespace LeanCFrontend.TypedSource.Coverage

open LeanCFrontend.Syntax (Loc)
open LeanCFrontend.Ast (CType QualType)

/-- The kind of a node of the tree, for matching it to the construct it was
typed from (`accepts`): its constructor's name, a conversion written as a
cast being `cast`. -/
def tag : ExprNode → String
  | .paren .. => "paren" | .sizeofExpr .. => "sizeofExpr" | .offsetof .. => "offsetof"
  | .typesCompatible .. => "typesCompatible" | .alignofExpr .. => "alignofExpr"
  | .unevaluatedBounds .. => "unevaluatedBounds" | .folded .. => "folded"
  | .foldedArgs .. => "foldedArgs" | .extension .. => "extension" | .plus .. => "plus"
  | .calleeWrappers .. => "calleeWrappers" | .staticCompoundLit .. => "staticCompoundLit"
  | .realImag .. => "realImag"
  | .generic .. => "generic" | .builtinCall .. => "builtinCall" | .atomicCompound .. => "atomicCompound"
  | .atomicOp .. => "atomicOp" | .vlaSizeofExpr .. => "vlaSizeofExpr" | .var .. => "var"
  | .intConst .. => "intConst" | .enumConst .. => "enumConst" | .floatConst .. => "floatConst"
  | .complexConst .. => "complexConst" | .stringLit .. => "stringLit" | .sizeofType .. => "sizeofType"
  | .alignofType .. => "alignofType" | .vlaSizeof .. => "vlaSizeof" | .vlaBoundExpr .. => "vlaBoundExpr"
  | .vmTypeName .. => "vmTypeName"
  | .conv _ _ fromCast _ _ => if fromCast then "cast" else "conv"
  | .unary .. => "unary" | .logNot .. => "logNot" | .arith .. => "arith" | .cmp .. => "cmp"
  | .ptrAdd .. => "ptrAdd" | .ptrDiff .. => "ptrDiff" | .vmPtrAdd .. => "vmPtrAdd" | .vmPtrDiff .. => "vmPtrDiff"
  | .logAnd .. => "logAnd" | .logOr .. => "logOr" | .cond .. => "cond" | .comma .. => "comma"
  | .deref .. => "deref" | .addrOf .. => "addrOf" | .labelAddr .. => "labelAddr" | .member .. => "member"
  | .bitField .. => "bitField" | .complexPart .. => "complexPart" | .assign .. => "assign"
  | .compoundAssign .. => "compoundAssign" | .ptrCompoundAssign .. => "ptrCompoundAssign"
  | .intPtrAddAssign .. => "intPtrAddAssign" | .incDec .. => "incDec" | .ptrIncDec .. => "ptrIncDec"
  | .vmPtrCompoundAssign .. => "vmPtrCompoundAssign" | .vmPtrIncDec .. => "vmPtrIncDec" | .call .. => "call"
  | .builtin .. => "builtin" | .vaArg .. => "vaArg" | .compoundLit .. => "compoundLit"
  | .stmtExpr .. => "stmtExpr" | .stmtExprValue .. => "stmtExprValue" | .vaListCopy .. => "vaListCopy"
  | .atomicLoad .. => "atomicLoad" | .atomicStore .. => "atomicStore" | .atomicExchange .. => "atomicExchange"
  | .atomicRMW .. => "atomicRMW" | .atomicCompareExchange .. => "atomicCompareExchange"
  | .atomicFence .. => "atomicFence" | .atomicSignalFence .. => "atomicSignalFence"

/-- The kinds of node a builtin call may type to, whose callee the node
implies (`builtinCall` names the builtin; the others are what typing made
of one). The nodes that only wrap one, `calleeWrappers` and `foldedArgs`,
are not among them: the node they wrap, with the same span, must be (the
Codex review). -/
def builtinTags : List String :=
  ["builtinCall", "builtin", "atomicOp", "atomicLoad", "atomicStore", "atomicExchange",
   "atomicRMW", "atomicCompareExchange", "atomicFence", "atomicSignalFence", "vaArg", "vaListCopy"]

/-- The kinds of node the syntax tree's expression `e` may be typed to
(`tag`), one of which must have exactly its span. Wrappers that keep what
typing folded (`folded`, `foldedArgs`, `unevaluatedBounds`, `vmTypeName`)
have the construct's span and hold it. -/
def accepts : Syntax.Expr → List String
  | .ident .. => ["var", "enumConst", "folded", "stringLit", "attrName"]
  | .int .. | .char .. | .bool .. => ["intConst"]
  | .nullptr .. => ["intConst", "cast"]
  | .float .. => ["floatConst", "complexConst"]
  | .string .. => ["stringLit", "text"]
  | .generic .. => ["generic"]
  | .stmtExpr .. => ["stmtExpr", "stmtExprValue", "folded"]
  | .index .. => ["deref", "vmTypeName"]
  | .call .. => ["call"] ++ builtinTags
  | .member .. | .arrow .. => ["member", "bitField", "complexPart"]
  | .postInc .. | .postDec .. => ["incDec", "ptrIncDec", "vmPtrIncDec", "atomicCompound"]
  | .compoundLit .. => ["compoundLit", "staticCompoundLit", "vmTypeName", "unevaluatedBounds"]
  | .unary _ op _ => match op with
    | .preInc | .preDec => ["incDec", "ptrIncDec", "vmPtrIncDec", "atomicCompound"]
    | .addrOf => ["addrOf", "labelAddr"]
    | .deref => ["deref"]
    | .plus => ["plus"]
    | .neg | .bitNot => ["unary", "folded"]
    | .lognot => ["logNot"]
  | .sizeofExpr .. => ["sizeofExpr", "vlaSizeofExpr"]
  | .sizeofType .. => ["sizeofType", "vlaSizeof", "unevaluatedBounds", "vmTypeName"]
  | .alignofType .. => ["alignofType", "unevaluatedBounds"]
  | .alignofExpr .. => ["alignofExpr"]
  | .cast .. => ["cast", "vmTypeName", "unevaluatedBounds", "compoundLit"]
  | .binary _ op _ _ => match op with
    | .logAnd => ["logAnd"]
    | .logOr => ["logOr"]
    | .lt | .gt | .le | .ge | .eq | .ne => ["cmp"]
    | .add | .sub => ["arith", "ptrAdd", "ptrDiff", "vmPtrAdd", "vmPtrDiff", "folded"]
    | _ => ["arith", "folded"]
  | .cond .. => ["cond"]
  | .assign .. => ["assign", "compoundAssign", "ptrCompoundAssign", "intPtrAddAssign", "vmPtrCompoundAssign",
                   "atomicCompound", "atomicOp", "atomicStore"]
  | .comma .. => ["comma", "vlaBoundExpr"]
  | .vaArg .. => ["vaArg", "vmTypeName"]
  | .offsetof .. => ["offsetof"]
  | .typesCompatible .. => ["typesCompatible"]
  | .extension .. => ["extension"]
  | .realImag .. => ["complexPart", "realImag"]
  | .labelAddr .. => ["labelAddr"]
  | .paren .. => ["paren"]

/-- The construct's name in the report. -/
def kindName : Syntax.Expr → String
  | .ident .. => "identifier" | .int .. => "integer constant" | .float .. => "floating constant"
  | .char .. => "character constant" | .string .. => "string literal" | .bool .. => "true/false"
  | .nullptr .. => "nullptr" | .generic .. => "_Generic" | .stmtExpr .. => "statement expression"
  | .index .. => "subscript" | .call .. => "call" | .member .. => "member (.)" | .arrow .. => "member (->)"
  | .postInc .. => "x++" | .postDec .. => "x--" | .compoundLit .. => "compound literal"
  | .unary _ op _ => match op with
    | .preInc => "++x" | .preDec => "--x" | .addrOf => "unary &" | .deref => "unary *"
    | .plus => "unary +" | .neg => "unary -" | .bitNot => "~" | .lognot => "!"
  | .sizeofExpr .. => "sizeof expression" | .sizeofType .. => "sizeof (type)"
  | .alignofType .. => "_Alignof (type)" | .alignofExpr .. => "__alignof__ expression"
  | .cast .. => "cast" | .binary .. => "binary operator" | .cond .. => "?:" | .assign .. => "assignment"
  | .comma .. => "comma" | .vaArg .. => "va_arg" | .offsetof .. => "offsetof"
  | .typesCompatible .. => "__builtin_types_compatible_p" | .extension .. => "__extension__"
  | .realImag .. => "__real__/__imag__" | .labelAddr .. => "&&label" | .paren .. => "parentheses"

/-- The typedef names a type was written with, at any depth (through
pointers, arrays, functions' return and parameter types, and the base of
an atomic type, `T * _Atomic`), into `acc`: not
below a typedef name, whose type's own names were written in the typedef's
declaration (which keeps them), so that the walk is as long as the type as
written, not as its tree (a chain of typedefs can make that exponentially
larger, tests/emitc/progs/typedef_chains.c). -/
partial def writtenNames (acc : Array String) : QualType → Array String
  | .mk _ _ (some n) => acc.push n
  | .mk t _ none =>
    match t with
    | .pointer q => writtenNames acc q
    | .array q _ => writtenNames acc q
    | .function (.mk r ps _ _) => ps.foldl writtenNames (writtenNames acc r)
    | .atomic b _ _ => writtenNames acc (.mk b {} none)
    | _ => acc

/-- The types a node holds as written: its type, and its type operand. -/
def nodeTypes (e : Expr) : Array QualType :=
  let own := #[e.ty]
  match e.ownNode with
  | .sizeofType q .. | .alignofType q .. | .vlaSizeof q _ => own.push q
  | .offsetof q .. => own.push q
  | .typesCompatible a b .. => own.push a |>.push b
  | .generic _ _ ts _ _ => ts.foldl (fun acc t => match t with | some q => acc.push q | none => acc) own
  | .compoundLit _ _ (some d) => own.push d.var.type
  | _ => own

/-- What the tree has: the kinds of node at each span (`Span.packed`), and
the typedef names of the types each holds (`nodeTypes`), the typedef
names of the type of each entity declared at a position (`atPos`: an
object, a function or a parameter, by the position of its identifier in
each of its declarations, with the names that declaration was spelt with,
`Ast.DeclLoc.spelling`), and every typedef name written anywhere in it
(`names`). -/
structure Index where
  tags : Std.HashMap Nat (Array String) := {}
  written : Std.HashMap Nat (Array String) := {}
  atPos : Std.HashMap SrcPos (Array String) := {}
  /-- The typedef names of the types of the members of each member
  declaration, by the position its specifiers start at
  (`Ast.Member.declRange`). -/
  members : Std.HashMap SrcPos (Array String) := {}
  /-- The typedef names of the declared type of each block-scope static
  object of variably modified type (`Stmt.vmStatic`), by its symbol: its
  global has the type lowered. -/
  vmStatics : Std.HashMap String (Array String) := {}
  /-- The typedef names of the type that `mode` attributes replace, by the
  position of the last of them (`WrittenPart.modeBase`). -/
  modes : Std.HashMap SrcPos (Array String) := {}
  names : Std.HashSet String := {}

namespace Index

def addTag (ix : Index) (sp : Span) (t : String) : Index :=
  { ix with tags := ix.tags.alter sp.packed fun
      | some ts => some (ts.push t)
      | none => some #[t] }

def addType (ix : Index) (q : QualType) : Index :=
  let ns := writtenNames #[] q
  if ns.isEmpty then ix else { ix with names := ns.foldl (·.insert ·) ix.names }

/-- The typedef names `ns` of the entity declared at `pos` (`atPos`). -/
def addAt (ix : Index) (pos : SrcPos) (ns : Array String) : Index :=
  { ix with atPos := ix.atPos.alter pos fun
      | some xs => some (xs ++ ns)
      | none => some ns }

/-- An entity of type `q` declared at `pos`. -/
def addEntity (ix : Index) (pos : SrcPos) (q : QualType) : Index :=
  (ix.addType q).addAt pos (writtenNames #[] q)

def addNodeTypes (ix : Index) (sp : Span) (qs : Array QualType) : Index :=
  let ns := qs.foldl writtenNames #[]
  if ns.isEmpty then ix else
  { ix with names := ns.foldl (·.insert ·) ix.names,
            written := ix.written.alter sp.packed fun
              | some xs => some (xs ++ ns)
              | none => some ns }

/-- The spans of an initialiser's braced lists, empty braces and compound
literals (the expressions in it are the source traversal's). -/
partial def addInit (ix : Index) : Init → Index
  | .list items _ sp => items.foldl (fun ix it => ix.addInit it.init) (ix.addTag sp "initList")
  | .empty _ _ sp => ix.addTag sp "initList"
  | .compound q _ sp i => (ix.addNodeTypes sp #[q]).addTag sp "compoundLit" |>.addInit i
  | _ => ix

def addExpr (ix : Index) (e : Expr) : Index :=
  let sp := e.span
  let ix := ix.addTag sp (tag e.ownNode)
  let ix := ix.addNodeTypes sp (nodeTypes e)
  match e.ownNode with
  | .paren _ inner =>
    -- The pairs inside the outermost one.
    (List.range inner).foldl (fun ix i =>
      ix.addTag (.ofPair (sp.first + i + 1) (sp.last - (i + 1))) "paren") ix
  | .compoundLit _ init _ => ix.addInit init
  | .calleeWrappers ws _ => ws.foldl (fun ix (op, s) => ix.addTag s op) ix
  | _ => ix

def addStmt (ix : Index) (s : Stmt) : Index :=
  match s with
  | .initObject _ q init => (ix.addType q).addInit init
  | .vmStatic sym q =>
    { ix.addType q with vmStatics := ix.vmStatics.insert sym (writtenNames #[] q) }
  | .typedef _ q | .vlaObject _ q _ _ _ => ix.addType q
  | .declare d => ix.addEntity d.var.loc d.var.type
  | _ => ix

def expr (ix : Index) (e : Expr) : Index := foldSrcE addExpr addStmt ix e
def stmt (ix : Index) (s : Stmt) : Index := foldSrcS addExpr addStmt ix s
def init (ix : Index) (i : Init) : Index := (foldSrcInit addExpr addStmt ix i).addInit i

def part (ix : Index) : WrittenPart → Index
  | .prototypeBound _ x ps => ps.foldl (fun ix (_, q) => ix.addType q) (ix.expr x)
  | .attrExpr _ _ x _ | .boundSize _ x => ix.expr x
  | .attrName _ _ _ ws _ sp =>
    ws.foldl (fun ix (op, s) => ix.addTag s op) (ix.addTag sp "attrName")
  | .star _ sp => ix.addTag sp "star"
  | .typeofType _ q _ sp => (ix.addNodeTypes sp #[q]).addTag sp "typeofType"
  | .atomicBase q _ sp => (ix.addNodeTypes sp #[q]).addTag sp "atomicBase"
  | .voidParam q _ sp => (ix.addNodeTypes sp #[q]).addTag sp "voidParam"
  | .modeBase q pos sp =>
    let ns := writtenNames #[] q
    { (ix.addType q).addTag sp "modeBase" with modes := ix.modes.alter pos fun
        | some xs => some (xs ++ ns)
        | none => some ns }
  | .text _ _ _ _ sp => ix.addTag sp "text"
  | .boundAssign _ ws _ _ => ws.foldl (fun ix (k, s) => ix.addTag s k) ix
  | .typeName q pos sp =>
    -- (A typedef's is at its identifier's position.)
    (ix.addNodeTypes sp #[q]).addAt pos (writtenNames #[] q)
  | .parens sps => sps.foldl (fun ix s => ix.addTag s "paren") ix

def fnType (ix : Index) (f : Ast.FunType) : Index := ix.addType (.ofType (.function f))

/-- The entity of type `q` declared at each of `ls`, with the typedef
names each declaration was spelt with (`Ast.DeclLoc.spelling`: a
function's type has none of its own, `F f;` with `typedef int F (void)`). -/
def declared (ix : Index) (q : QualType) (ls : Array Ast.DeclLoc) (more : Array String := #[]) : Index :=
  let own := writtenNames more q
  ls.foldl (init := ix.addType q) fun ix l =>
    let sp := l.spelling
    let ns := sp.type.toArray ++ sp.ret.toArray ++ sp.params.filterMap id
    { (ix.addAt l.loc (own ++ ns)) with names := ns.foldl (·.insert ·) ix.names }

def function (ix : Index) (d : FunctionDecl) : Index :=
  let ix := ix.declared (.ofType (.function d.type)) d.declLocs
  match d.body with
  | none => ix
  | some b =>
    let ix := b.params.foldl (fun ix p => (ix.addEntity p.var.loc p.var.type).addType p.incoming) ix
    let ix := ix.addType b.ret
    let ix := ix.stmt b.body
    let ix := b.typeofOperands.foldl expr ix
    let ix := b.constExprs.foldl (fun ix c => ix.expr c.expr) ix
    b.writtenParts.foldl part ix

def staticInit (ix : Index) : Option StaticObjInit → Index
  | some i => ix.init i.init
  | none => ix

/-- Everything the program `t` has. -/
def ofProgram (t : Program) : Index := Id.run do
  let mut ix : Index := {}
  for (_, q) in t.typedefs do ix := ix.addType q
  for c in t.composites ++ t.sourceOnly.composites do
    for m in c.members do
      ix := ix.addType m.type
      if let some r := m.declRange then
        let ns := writtenNames #[] m.type
        ix := { ix with members := ix.members.alter r.start fun
                  | some xs => some (xs ++ ns)
                  | none => some ns }
  for i in t.globalInits ++ t.sharedGlobalInits ++ t.sourceOnly.globalInits do ix := ix.staticInit i
  for d in t.functions ++ t.sharedFunctions ++ t.sourceOnly.functions ++ t.replacedFunctions do
    ix := ix.function d
  -- (After the functions, whose `vmStatic` statements give the declared
  -- types of their objects.)
  for g in t.globals ++ t.sharedGlobals ++ t.sourceOnly.globals do
    ix := ix.declared g.type g.declLocs ((ix.vmStatics[g.symbol]?).getD #[])
  for v in t.sourceOnly.locals do ix := ix.addEntity v.loc v.type
  ix := t.typeofOperands.foldl expr ix
  ix := t.constExprs.foldl (fun ix c => ix.expr c.expr) ix
  ix := t.writtenParts.foldl part ix
  return ix

def has (ix : Index) (first last : Nat) (ok : String → Bool) : Bool :=
  match ix.tags[(Span.ofPair first last).packed]? with
  | some ts => ts.any ok
  | none => false

end Index

/-- A construct of the syntax tree that the tree does not keep: what it is
(`kind`), where it is written (`context`: in a function body, at file
scope, in an attribute, ...), and its location. -/
structure Gap where
  kind : String
  context : String
  loc : Loc
  /-- The kinds of node the tree has with the construct's span. -/
  found : Array String := #[]

/-- The result of the check: how many constructs were checked, those not
kept (`gaps`), and the count of each kind of construct left out
(`excluded`). -/
structure Report where
  checked : Nat := 0
  gaps : Array Gap := #[]
  excluded : Std.HashMap String Nat := {}

/-- The attributes whose arguments the tree keeps (normalised names):
`aligned`'s as a `ConstExpr`, the positions of `alloc_size` and
`alloc_align` and `malloc`'s arguments as `WrittenPart.attrExpr` and
`attrName`, `mode`'s as an `attrName`, and the string arguments of the
attributes typing reads as strings (`WrittenPart.text`). -/
def keptAttrs : List String :=
  ["aligned", "alloc_size", "alloc_align", "malloc", "mode", "section", "alias", "visibility",
   "tls_model", "deprecated", "nodiscard"]

/-- An attribute's name without the `__` around it. -/
def normAttr (n : String) : String :=
  if n.startsWith "__" && n.endsWith "__" && n.length > 4 then ((n.drop 2).dropEnd 2).toString else n

/-- Whether typing keeps the arguments of the attribute `a` (on a pointer
declarator when `pointer`), as `Elab.processAttr` takes it: a standard
attribute (`[[...]]` without the `gnu` namespace) only when it is the
standard `deprecated` (not on a pointer declarator) or `nodiscard`, any
other being ignored; a GNU one when it is one of `keptAttrs` but
`nodiscard`, which is only standard. -/
def keepsArgs (a : Syntax.Attribute) (pointer : Bool) : Bool :=
  let .mk _ ns name _ std := a
  let n := normAttr name
  if std && !(ns == some "gnu" || ns == some "__gnu__") then
    ns.isNone && ((n == "deprecated" && !pointer) || n == "nodiscard")
  else keptAttrs.contains n && n != "nodiscard"

structure Ctx where
  ix : Index
  toks : Array Syntax.Token
  context : String
  /-- The typedef names of the type of the entity, or of the type name in
  an expression, whose declarator is being walked: those of its
  parameters' declarations are among them. -/
  inType : Option (Array String) := none

abbrev M := ReaderT Ctx (StateM Report)

def exclude (what : String) : M Unit :=
  modify fun r => { r with excluded := r.excluded.alter what fun
    | some n => some (n + 1)
    | none => some 1 }

def gap (kind : String) (l : Loc) : M Unit := do
  let c := (← read).context
  let found := ((← read).ix.tags[(Span.ofPair l.first l.last).packed]?).getD #[]
  modify fun r => { r with gaps := r.gaps.push { kind, context := c, loc := l, found } }

def checkSpan (kind : String) (l : Loc) (ok : String → Bool) : M Unit := do
  modify fun r => { r with checked := r.checked + 1 }
  if !(← read).ix.has l.first l.last ok then gap kind l

def within (c : String) (x : M Unit) : M Unit :=
  withReader (fun r => { r with context := c }) x

/-- The typedef names written in a type name's specifiers (not those in
the expressions inside it: their own nodes are checked), and in its
declarator's parameters. -/
partial def typedefNamesOfSpecs (specs : Array Syntax.DeclSpec) : Array (String × Loc) :=
  specs.foldl (init := #[]) fun acc s => match s with
    | .type (.typedefName l n) => acc.push (n, l)
    | _ => acc

/-- Whether a callee is an identifier, inside parentheses, `&` and `*`. -/
partial def calleeIdent : Syntax.Expr → Bool
  | .ident .. => true
  | .paren _ x | .unary _ .addrOf x | .unary _ .deref x => calleeIdent x
  | _ => false

/-- Whether an attribute is `mode`. -/
def isMode (a : Syntax.Attribute) : Bool := match a with
  | .mk _ _ n _ _ => normAttr n == "mode"

/-- The attributes of a declarator (not those inside its parameters). -/
partial def declAttrs : Syntax.Declarator → Array Syntax.Attribute
  | .mk ptrs dd => ptrs.foldl (fun acc (.mk _ _ as) => acc ++ as) (direct dd)
where
  direct : Syntax.DirectDecl → Array Syntax.Attribute
    | .name _ _ as => as
    | .abstract => #[]
    | .paren _ as d => as ++ declAttrs d
    | .array _ inner _ _ _ as | .func _ inner _ as => direct inner ++ as

/-- The place of the identifier a declarator declares, if any. -/
partial def declName? : Syntax.Declarator → Option Loc
  | .mk _ dd => go dd
where
  go : Syntax.DirectDecl → Option Loc
    | .name l _ _ => some l
    | .paren _ _ d => declName? d
    | .array _ inner _ _ _ _ | .func _ inner _ _ => go inner
    | .abstract => none

/-- The identifier a declarator declares. -/
partial def declIdent? : Syntax.Declarator → Option String
  | .mk _ dd => go dd
where
  go : Syntax.DirectDecl → Option String
    | .name _ n _ => some n
    | .paren _ _ d => declIdent? d
    | .array _ inner _ _ _ _ | .func _ inner _ _ => go inner
    | .abstract => none

/-- The identifier list of a function definition's declarator (K&R). -/
partial def identListOf : Syntax.Declarator → Array (Loc × String)
  | .mk _ dd => go dd
where
  go : Syntax.DirectDecl → Array (Loc × String)
    | .func _ (.name ..) (.identList ns) _ => ns
    | .func _ inner _ _ | .array _ inner _ _ _ _ => go inner
    | .paren _ _ d => identListOf d
    | .name .. | .abstract => #[]

/-- The place of the last `_Atomic` qualifier among declaration
specifiers, if any: the span of the type it makes atomic, as written
(`WrittenPart.atomicBase`). -/
def atomicQual? (specs : Array Syntax.DeclSpec) : Option Loc :=
  specs.foldl (init := none) fun acc s => match s with
    | .qual l .atomic => some l
    | _ => acc

/-- The typedef names of the types that the `mode` attributes among `as`
replace (`WrittenPart.modeBase`, at the last of those applied). -/
def modeNames (ix : Index) (as : Array Syntax.Attribute) : Array String :=
  as.foldl (init := #[]) fun acc a =>
    if isMode a then
      let .mk l _ _ _ _ := a
      acc ++ (ix.modes[l.pos]?).getD #[]
    else acc

mutual

partial def expr (e : Syntax.Expr) : M Unit := do
  let l := e.loc
  let ix := (← read).ix
  -- The callee of a builtin call: implied by the call's node, but for the
  -- parentheses around it.
  let skipCallee : Bool := match e with
    | .call cl fn _ => calleeIdent fn &&
        !ix.has cl.first cl.last (· == "call") &&
        ix.has cl.first cl.last (builtinTags.contains ·)
    | _ => false
  let acc := accepts e
  checkSpan (kindName e) l (acc.contains ·)
  -- The typedef names of a type name inside the expression: in the types
  -- the node with the expression's span holds.
  let names := (ix.written[(Span.ofPair l.first l.last).packed]?).getD #[]
  let typeName (tn : Syntax.TypeName) : M Unit := typeNameIn tn names
  match e with
  | .ident .. | .int .. | .float .. | .char .. | .string .. | .bool .. | .nullptr .. | .labelAddr .. => pure ()
  | .generic _ c as =>
    expr c
    for a in as do
      let .mk _ t x := a
      if let some t := t then typeName t
      expr x
  | .stmtExpr _ s => stmt s
  | .index _ a b => expr a; expr b
  | .call _ fn args =>
    if skipCallee then calleeParens fn else expr fn
    for a in args do expr a
  | .member _ x _ | .arrow _ x _ | .postInc _ x | .postDec _ x | .unary _ _ x | .sizeofExpr _ x
  | .alignofExpr _ x | .extension _ x | .realImag _ _ x | .paren _ x => expr x
  | .compoundLit _ t items braces =>
    typeName t
    initList braces items
  | .sizeofType _ t | .alignofType _ _ t => typeName t
  | .cast _ t x => typeName t; expr x
  | .binary _ _ a b | .assign _ _ a b | .comma _ a b => expr a; expr b
  | .cond _ a b c => expr a; expr b; expr c
  | .vaArg _ x t => expr x; typeName t
  | .offsetof _ t ds =>
    typeName t
    for d in ds do designator d
  | .typesCompatible _ a b => typeName a; typeName b

/-- The parentheses, `&` and `*` around a builtin's callee, and not the
identifier. -/
partial def calleeParens (fn : Syntax.Expr) : M Unit := do
  match fn with
  | .paren l x =>
    checkSpan "parentheses" l (· == "paren")
    calleeParens x
  | .unary l .addrOf x =>
    checkSpan "unary &" l (· == "addrOf")
    calleeParens x
  | .unary l .deref x =>
    checkSpan "unary *" l (· == "deref")
    calleeParens x
  | _ => exclude "callee of a builtin call (implied by the call's node)"

/-- The typedef names of the specifiers `specs` of the declarators `ds`:
with an `_Atomic` qualifier among them, each among the typedef names of
the type it makes atomic as written, its `atomicBase` part at the
qualifier's span (which must be there); otherwise each among `names`,
those of the types of the node of the expression they are in, or,
outside an expression, among the written names of the declared entity's
type, for each declarator; or, for a declarator whose `mode` attributes
replace its type, among the names of the type they replace
(`modeBase`, found by the attributes of the specifiers, of the
declarator, and `extra`, those of each declarator outside it, before and
after it: `T x __attribute__ ((mode (QI)));`). -/
partial def typedefs (specs : Array Syntax.DeclSpec) (ds : Array Syntax.Declarator)
    (names : Option (Array String)) (extra : Array (Array Syntax.Attribute) := #[]) : M Unit := do
  let ix := (← read).ix
  if let some l := atomicQual? specs then
    checkSpan "_Atomic" l (· == "atomicBase")
    let base := (ix.written[(Span.ofPair l.first l.last).packed]?).getD #[]
    for (n, nl) in typedefNamesOfSpecs specs do
      modify fun r => { r with checked := r.checked + 1 }
      if !base.contains n then gap s!"typedef name '{n}' under _Atomic" nl
    return
  let specAttrs := specs.filterMap fun | .attr a => some a | _ => none
  -- (Those of each declarator's type, and of the specifiers' alone.)
  let modes := ds.mapIdx fun i d => modeNames ix (specAttrs ++ declAttrs d ++ (extra[i]?).getD #[])
  let allModes := modes.foldl (· ++ ·) (modeNames ix specAttrs)
  let inType := (← read).inType
  -- The typedef names of each declarator's entity, found at its
  -- identifier's position, or those of the enclosing declarator's (for a
  -- parameter of a prototype).
  let ents := ds.map fun d => ((declName? d).bind fun l => ix.atPos[l.pos]?) <|> inType
  for (n, l) in typedefNamesOfSpecs specs do
    modify fun r => { r with checked := r.checked + 1 }
    match names <|> (if names.isNone && ds.isEmpty then inType else none) with
    | some ns => if !ns.contains n && !allModes.contains n then gap s!"typedef name '{n}' in a type name" l
    | none =>
      if !ds.isEmpty && ents.all (·.isSome) then
        if (ents.zip modes).any fun (e, m) => !(e.getD #[]).contains n && !m.contains n then
          gap s!"typedef name '{n}'" l
      else
        -- (A typedef's, a member's: no entity at a position.)
        exclude "typedef name of a declarator with no entity at its position (checked against all the tree's typedef names)"
        if !ix.names.contains n then gap s!"typedef name '{n}'" l

/-- A type name in an expression, whose typedef names must be among
`names`, those of the node's types. -/
partial def typeNameIn (tn : Syntax.TypeName) (names : Array String) : M Unit := do
  let .mk _ specs d := tn
  typedefs specs #[d] (some names)
  specsParts specs
  -- (Its parameters' typedef names are among the node's too.)
  withReader (fun c => { c with inType := some names }) (declarator d)

/-- The parts of declaration specifiers that are expressions or type names
(`typeof`, `_Alignas`, `_Atomic (T)`, attributes, structure and
enumeration bodies), and the typedef names in them. -/
partial def specsParts (specs : Array Syntax.DeclSpec) : M Unit := do
  for s in specs do
    match s with
    | .type ts => typeSpec ts
    | .alignasType _ t => typeName t
    | .alignasExpr _ x => expr x
    | .attr a => attr a
    | _ => pure ()

partial def typeSpec (ts : Syntax.TypeSpec) : M Unit := do
  match ts with
  | .typeofExpr _ _ _ x => expr x
  | .typeofType l _ _ t =>
    checkSpan "typeof (type name)" l (· == "typeofType")
    let names := ((← read).ix.written[(Span.ofPair l.first l.last).packed]?).getD #[]
    typeNameIn t names
  | .atomic l t =>
    -- (Against its `atomicBase` part, which has the operand as written.)
    checkSpan "_Atomic (type name)" l (· == "atomicBase")
    let names := ((← read).ix.written[(Span.ofPair l.first l.last).packed]?).getD #[]
    typeNameIn t names
  | .struct _ (.mk _ attrs _ members trailing _) =>
    for a in attrs do attr a
    if let some ms := members then
      for m in ms do
        match m with
        | .field l specs ds =>
          -- (Checked against the types of the declaration's members, when
          -- the tree has them at its position; otherwise against all the
          -- tree's typedef names, not an enclosing entity's.)
          let ms := (← read).ix.members[l.pos]?
          withReader (fun c => { c with inType := ms }) do
            let named := ds.filterMap fun (.mk _ d _ as) => d.map (·, as)
            specs' specs (named.map (·.1)) (named.map (·.2))
            for d in ds do
              let .mk _ decl w as := d
              if let some decl := decl then declarator decl
              if let some w := w then expr w
              for a in as do attr a
        | .staticAssert _ c msg => staticAssert c msg
        | .pragma .. => pure ()
    for a in trailing do attr a
  | .enum _ (.mk attrs _ u es trailing _) =>
    for a in attrs do attr a
    if let some u := u then
      -- (The underlying type, against its `typeName` part.)
      let .mk ul _ _ := u
      typeNameIn u (((← read).ix.written[(Span.ofPair ul.first ul.last).packed]?).getD #[])
    if let some es := es then
      for e in es do
        let .mk _ _ as v := e
        for a in as do attr a
        if let some v := v then expr v
    for a in trailing do attr a
  | .base .. | .typedefName .. => pure ()

/-- Declaration specifiers of a declaration: their parts, and their
typedef names, which must be written names of the tree's types. -/
partial def specs' (specs : Array Syntax.DeclSpec) (ds : Array Syntax.Declarator)
    (extra : Array (Array Syntax.Attribute) := #[]) : M Unit := do
  typedefs specs ds none extra
  specsParts specs

/-- A type name outside an expression (in `_Alignas`; those of `typeof`,
`_Atomic (T)` and an enumeration's underlying type are checked against
their written parts, `typeNameIn`): its typedef names are a
declaration's. -/
partial def typeName (tn : Syntax.TypeName) : M Unit := do
  let .mk _ specs d := tn
  specs' specs #[d]
  declarator d

partial def attr (a : Syntax.Attribute) (pointer : Bool := false) : M Unit := do
  let .mk _ _ name args _ := a
  let n := normAttr name
  match args with
  | .exprs xs =>
    if keepsArgs a pointer then within s!"attribute '{n}'" do
      for x in xs do expr x
    else if keptAttrs.contains n then
      for _ in xs do exclude s!"argument of attribute '{n}' where typing ignores it"
    else
      for _ in xs do exclude s!"argument of attribute '{n}' (not an expression of the program)"
  | .tokens _ => exclude "arguments of a standard attribute kept as tokens"
  | .none => pure ()

/-- An attribute of a statement or a label, whose arguments typing does not
type (GCC ignores them, but for `assume`'s, which it does not evaluate,
and whose number typing checks, `Elab.checkStmtAttrs`). -/
partial def stmtAttr (a : Syntax.Attribute) : M Unit := do
  let .mk _ _ name args _ := a
  match args with
  | .exprs xs => for _ in xs do exclude s!"argument of a statement attribute ('{normAttr name}', not typed)"
  | .tokens _ => exclude "arguments of a standard attribute kept as tokens"
  | .none => pure ()

/-- The declarator `d` of an entity: those of its parameters are walked
with the entity's typedef names (`Ctx.inType`), when it has a position
(otherwise with the enclosing entity's). -/
partial def entityDeclarator (d : Syntax.Declarator) : M Unit := do
  let ix := (← read).ix
  match (declName? d).bind fun l => ix.atPos[l.pos]? with
  | some ns => withReader (fun c => { c with inType := some ns }) (declarator d)
  | none => declarator d

partial def declarator (d : Syntax.Declarator) : M Unit := do
  let .mk ptrs dd := d
  for p in ptrs do
    let .mk _ _ as := p
    for a in as do attr a (pointer := true)
  directDecl dd

partial def directDecl (dd : Syntax.DirectDecl) : M Unit := do
  match dd with
  | .name _ _ as => for a in as do attr a
  | .abstract => pure ()
  | .paren _ as d => for a in as do attr a
                     declarator d
  | .array _ inner _ _ size as =>
    directDecl inner
    match size with
    | .expr x => expr x
    | .star l => checkSpan "[*]" l (· == "star")
    | .none => pure ()
    for a in as do attr a
  | .func _ inner ps as =>
    directDecl inner
    match ps with
    | .prototype params _ =>
      for p in params do
        let .mk pl specs decl pas := p
        let ix := (← read).ix
        if params.size == 1 && ix.has pl.first pl.last (· == "voidParam") then
          -- (`(V)`, a sole `void` parameter: against its `voidParam`.)
          typedefs specs #[decl] (some ((ix.written[(Span.ofPair pl.first pl.last).packed]?).getD #[])) #[pas]
          specsParts specs
        else specs' specs #[decl] #[pas]
        -- (A parameter of a definition is an entity: the prototypes in
        -- its declarator are checked against its own type's names.)
        entityDeclarator decl
        for a in pas do attr a
    | .identList _ | .empty => pure ()
    for a in as do attr a

partial def designator (d : Syntax.Designator) : M Unit := do
  match d with
  | .field .. => pure ()
  | .index _ x => expr x
  | .range _ a b => expr a; expr b

partial def initList (l : Loc) (items : Array Syntax.InitItem) : M Unit := do
  checkSpan "braced initialiser" l (· == "initList")
  for it in items do
    let .mk ds i := it
    for d in ds do designator d
    initializer i

partial def initializer (i : Syntax.Initializer) : M Unit := do
  match i with
  | .expr x => expr x
  | .list l items => initList l items

partial def staticAssert (c : Syntax.Expr) (msg : Option (Loc × Syntax.StrLit)) : M Unit := do
  expr c
  if let some (ml, _) := msg then checkSpan "_Static_assert message" ml (· == "text")

partial def declaration (d : Syntax.Declaration) : M Unit := do
  match d with
  | .mk _ specs inits =>
    -- (A declaration that declares nothing, `F;` or `int;`, has no
    -- entity whose type would keep its typedef names: GCC warns.)
    if inits.isEmpty then
      -- (But for the type an `_Atomic` qualifier makes atomic, which its
      -- `atomicBase` keeps.)
      if (atomicQual? specs).isSome then typedefs specs #[] none
      else for _ in typedefNamesOfSpecs specs do exclude "typedef name of a declaration that declares nothing"
      specsParts specs
    else
      specs' specs (inits.map fun (.mk _ _ d _ _ _) => d) (inits.map fun (.mk _ lead _ _ as _) => lead ++ as)
    for i in inits do
      let .mk _ lead decl _ as init := i
      for a in lead do attr a
      entityDeclarator decl
      for a in as do attr a
      if let some init := init then initializer init
  | .staticAssert _ c msg => staticAssert c msg

partial def stmt (s : Syntax.Stmt) : M Unit := do
  match s with
  | .labeled _ _ as s => for a in as do stmtAttr a
                         stmt s
  | .case _ e s => expr e; stmt s
  | .caseRange _ a b s => expr a; expr b; stmt s
  | .default _ s | .withPragma _ _ s => stmt s
  | .compound _ items =>
    for it in items do
      match it with
      | .decl d => declaration d
      | .stmt s => stmt s
  | .expr _ as e =>
    for a in as do stmtAttr a
    if let some e := e then expr e
  | .if _ c t e => expr c; stmt t; if let some e := e then stmt e
  | .switch _ e b | .while _ e b => expr e; stmt b
  | .doWhile _ b c => stmt b; expr c
  | .for _ i c st b =>
    match i with
    | .expr x => expr x
    | .decl d => declaration d
    | .none => pure ()
    if let some c := c then expr c
    if let some x := st then expr x
    stmt b
  | .computedGoto _ x => expr x
  | .return _ e => if let some e := e then expr e
  | .asm (.mk _ _ _ _ outs ins _ _) =>
    for o in outs ++ ins do
      let .mk _ _ _ x := o
      expr x
  | .goto .. | .continue _ | .break _ | .pragma .. => pure ()

end

/-- Check the translation unit `tu`, parsed from `toks`, against the tree
`t` typed from it. -/
def check (toks : Array Syntax.Token) (tu : Syntax.TranslationUnit) (t : Program) : Report :=
  let ix := Index.ofProgram t
  let run : M Unit := do
    for d in tu.decls do
      match d with
      | .decl d => within "file scope" (declaration d)
      | .func f =>
        within "function definition" do
          specs' f.specs #[f.decl]
          entityDeclarator f.decl
          -- (A K&R parameter's declaration: checked against the type of
          -- the parameter, which is at its identifier in the list.)
          let krNames := identListOf f.decl
          for k in f.krDecls do
            let ns : Option (Array String) := match k with
              | .mk _ _ inits => inits.foldl (init := some #[]) fun acc (.mk _ _ d _ _ _) =>
                  match acc, declIdent? d with
                  | some xs, some n => match krNames.find? (·.2 == n) with
                    | some (l, _) => (ix.atPos[l.pos]?).map (xs ++ ·)
                    | none => none
                  | _, _ => none
              | .staticAssert .. => none
            withReader (fun c => { c with inType := ns }) (declaration k)
          stmt f.body
      | .asm .. | .pragma .. | .empty _ => pure ()
  ((run.run { ix, toks, context := "" }).run {}).2

/-- The source of the tokens `first` to `last`, at most `max` characters. -/
def source (toks : Array Syntax.Token) (first last : Nat) (max : Nat := 60) : String := Id.run do
  let mut s := ""
  for i in [first:last + 1] do
    let some t := toks[i]? | break
    if t.kind matches .pragma _ then continue
    s := s ++ (if s.isEmpty then "" else " ") ++ Syntax.Print.tokKind t.kind
    if s.length > max then return (s.take max).toString ++ " ..."
  return s

/-- The report as text: a line for each construct not kept, by position,
then the summary, the constructs left out by kind. -/
def Report.render (r : Report) (toks : Array Syntax.Token) : String := Id.run do
  let mut out := ""
  for g in r.gaps do
    let p := g.loc.pos
    let sys := (toks[g.loc.first]?.map (·.sysHeader)).getD false
    out := out ++ s!"{p.file}:{p.line}:{p.col}: not kept: {g.kind} ({g.context}{if sys then ", system header" else ""}): " ++
      source toks g.loc.first g.loc.last ++
      s!" [tokens {g.loc.first}-{g.loc.last}" ++
      (if g.found.isEmpty then "" else s!"; the tree has {", ".intercalate g.found.toList}") ++ "]\n"
  let ex := r.excluded.toArray.qsort (fun a b => a.1 < b.1)
  for (k, n) in ex do out := out ++ s!"left out: {n} {k}\n"
  out := out ++ s!"typed coverage: {r.checked} constructs checked, {r.gaps.size} not kept\n"
  return out

end LeanCFrontend.TypedSource.Coverage
