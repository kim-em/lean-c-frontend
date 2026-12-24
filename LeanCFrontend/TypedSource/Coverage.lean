/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Syntax.Attr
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

Each typedef name must be the `written` name of the tree's type at its
place in the type it is written in (#521): the type a declaration's
specifiers give is found by following its declarator through the type it
declares (`declViews`: a pointer's pointee, an array's element, a
function's result and each parameter, an atomic type's base), so that
`_Atomic (T (*)(T))` needs both `T`s; the walk stops at a typedef name of
the tree's type (`View.named`: `sizeof (T *)` does not pass for a tree's
`sizeof (P)` with `typedef T *P`). The type is, for a type name inside
an expression (a cast, a compound literal, `sizeof`, `_Alignof`,
`va_arg`, `offsetof`, a generic association,
`__builtin_types_compatible_p`), one the node of that expression holds
(its type, or the operand's); for a declarator, the type of the entity
declared at its identifier, with the names its declaration was spelt
with (`Ast.DeclLoc.spelling`), or of the members of a member declaration,
the typedef's own `typeName`, a K&R parameter's; a declarator with no
entity at its position is checked against all the tree's typedef names,
and counted as left out. One written under `_Atomic` (`_Atomic (T)`, or
`_Atomic T` with the qualifier) must be the written name of the type
`_Atomic` makes atomic, which the atomic type's base does not keep
(`WrittenPart.atomicBase`, at the span of the specifier or of the
qualifier, which must be there; #518). One of a declarator whose type
`mode` attributes replace may be a written name of the type they replace
(`WrittenPart.modeBase`, at the last of them), and one of a sole `void`
parameter, `(V)`, must be one of its `WrittenPart.voidParam` (#518).
Inside the type of an entity declared more than once, composed from its
declarations, a name must be one of the declaration's own type: its
`WrittenPart.declaredType` at its identifier's span, or a parameter's
`WrittenPart.param` (`View.inside`, #524).

The declarators are checked too (#524): the identifier each declares
must be that of an entity declared at its position (`declaredName`: an
object, a function, a parameter, a typedef's `typeName`, `Index.declNames`;
a member by its name, a K&R parameter by its name in the list); each
pointer (with the qualifiers after its `*`, inside a type), array and
function declarator (with as many parameters as its list, and `...` if
the list has it) must be one in the tree's type at its place (`derive`),
and the qualifiers of the specifiers those of the type they give inside
it (`const int *p` is not `int *const p`; those of a whole type are not
checked, which a cast's result and a parameter in the function type drop);
a type name's types must be there; the parentheses of a declarator must
be a `WrittenPart.parens` with their span; an assembler name, the `text`
of owner `asm`; and every parameter declaration but a sole `void` one
must have its `WrittenPart.param`, with its identifier, a type of its
declarator's derivation, the type the adjustment gives, and the
qualifiers the function type drops (`paramDecl`).

The initialisers and statements are checked too (#527): each braced list
(empty braces too) must have a list of the tree with its span
(`Index.lists`) with as many items, the one that keeps the most being
compared, each item with its designators, no more (`DesigKey`: each
designator's span, its kind, a member's name, the spans of its
expressions), and its initialiser at its span (`ItemKey`); so must
`__builtin_offsetof`'s designators, in its node. The tree's statements
have no spans, so each statement with an expression is found by that
expression's span (`stmtKind`): an `if` by its condition's, with its
`else` if one is written (`Stmt.ite`'s `none`, or a `null` statement for
`else ;`), `while`, `do`, `switch`, `for` (its condition, or else its
step, with its first clause's kind and its step's span), `return e;`, an
expression statement (an assignment to a `__vla_bound` object, the
`Stmt.vlaBound` of that bound) and a computed `goto`; each must be a
statement of that kind with that expression, whose branches and body are
null statements if and only if those written are (`nullBranch`). An
`asm` statement must be one at its position, with its operand counts, and
a `#pragma` one with its position and text. A sole `void` parameter,
`(void)` or `(V)`, must have its `WrittenPart.voidParam` of type `void`,
and C23's `()` none. A statement without an expression is counted as left
out (`noSpan`).

Each construct PLAN.md's *Staged elaboration* names must have a node or
part of its own with exactly its written span, not only its parts (#530):
an initialiser's item its `InitItem.span` and its designator list its
`InitItem.designatorList` (`ItemKey`, in the list compared); a compound
assignment one of its nodes with its operator (`opTag`, `compoundOp?`);
the operand of `sizeof` and `__alignof__` the operand of the node with
the whole expression's span (`Index.operandTag`), and of
`typeof` an operand the tree keeps as one (`typeofOperands`, a
`Stmt.typeofOperand`, a bound without a name, `typeofBounds`); the type
name of `sizeof`, `_Alignof` and `typeof` its `WrittenPart.typeName` at
its span, against whose type it is checked; `sizeof (type-name)` and `_Alignof` their own nodes (`accepts`:
not a wrapper of their bounds); each array declarator whose size is not
an array bound's `ConstExpr` (`ConstSite.arrayBound`), and each `[*]`,
its `WrittenPart.vlaDeclarator` at its span, and one of fixed length
none; a call of an atomic builtin its `builtinCall` of that name
(`atomicCallee?`), unless a declaration hides the builtin
(`Index.idents`) and the call is one of the variable it declares; a
statement expression its `stmtExpr`; and parentheses their `paren` node
or `WrittenPart.parens`. An identifier with an `enumConst` node must be
that constant's name, so that an array bound of fixed length is not
another constant's. A declaration that declares
nothing (`T;`) is checked against its `WrittenPart.typeName` at the
declaration's span.

What the check leaves out, each counted by kind in the report
(`Report.excluded`): the arguments of attributes whose arguments are not
expressions of the program (`format (printf, 1, 2)`, `nonnull (1)`,
`access (read_only, 1)`, `cleanup`'s, which typing refuses), and of
the attributes typing ignores (on a statement or a label, before the tag
of a specifier without a body, alone in a parameter list) but those GCC
types there, which typing keeps (`WrittenPart.attrExpr`, #520, #548:
`assume`'s, and those of `Syntax.ignoredAttrArgs`), the statements without an expression (a
label, `case`, `default`, a compound or null statement, `goto`, `break`,
`continue`, `return;`, a `for` without a condition or a step), and the
keywords and punctuation of statements, declarators and specifiers,
which have no spans of their own: they are implied by the node (a
`Stmt`, a type) they give, but for those checked above.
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

/-- The tag of a compound assignment's node with the operator `op`
(`+=`, as written), which only those nodes have (#530):
`compoundAssign`, `ptrCompoundAssign`, `intPtrAddAssign`,
`vmPtrCompoundAssign` and `atomicCompound`. -/
def opTag (op : String) : String := s!"compound assignment {op}"

/-- The operator of an arithmetic compound assignment (`+=`). -/
def arithOpAssign : Ast.ArithOp → String
  | .add => "+=" | .sub => "-=" | .mul => "*=" | .div => "/=" | .rem => "%=" | .shl => "<<="
  | .shr => ">>=" | .bitAnd => "&=" | .bitXor => "^=" | .bitOr => "|="

/-- The operator of the compound assignment the node `n` is, if it is one
(#530). -/
def compoundOp? : ExprNode → Option String
  | .compoundAssign op .. => some (arithOpAssign op)
  | .ptrCompoundAssign _ _ _ sub | .vmPtrCompoundAssign _ _ _ sub => some (if sub then "-=" else "+=")
  | .intPtrAddAssign .. => some "+="
  | .atomicCompound op _ (some _) _ => some op
  | _ => none

/-- The name of an atomic builtin (`__atomic_*`, `__c11_atomic_*`,
`__sync_*`) that a call's callee is (inside parentheses, `&` and `*`), if
it is one: the call must be its `builtinCall` with that name, with the
call's span (#530). The C11 generic functions of `<stdatomic.h>` are
macros, which are these builtins after preprocessing. -/
partial def atomicCallee? : Syntax.Expr → Option (Loc × String)
  | .ident l n =>
    if n.startsWith "__atomic_" || n.startsWith "__c11_atomic_" || n.startsWith "__sync_" then some (l, n) else none
  | .paren _ x | .unary _ .addrOf x | .unary _ .deref x => atomicCallee? x
  | _ => none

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
  -- (The construct's own node, #530: not a `folded` value, which a
  -- statement expression's node holds.)
  | .stmtExpr .. => ["stmtExpr"]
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
  -- (The construct's own node, #530, which a wrapper keeping its bounds,
  -- `unevaluatedBounds` or `vmTypeName`, holds with the same span.)
  | .sizeofType .. => ["sizeofType", "vlaSizeof"]
  | .alignofType .. => ["alignofType"]
  | .alignofExpr .. => ["alignofExpr"]
  | .cast .. => ["cast", "vmTypeName", "unevaluatedBounds", "compoundLit"]
  | .binary _ op _ _ => match op with
    | .logAnd => ["logAnd"]
    | .logOr => ["logOr"]
    | .lt | .gt | .le | .ge | .eq | .ne => ["cmp"]
    | .add | .sub => ["arith", "ptrAdd", "ptrDiff", "vmPtrAdd", "vmPtrDiff", "folded"]
    | _ => ["arith", "folded"]
  | .cond .. => ["cond"]
  -- (A compound assignment one of its own nodes, with its operator, which
  -- `opTag` adds; a simple one one of a simple assignment, #530.)
  | .assign _ none _ _ => ["assign", "atomicStore", "atomicOp"]
  | .assign _ (some op) _ _ => [opTag (Syntax.Print.binaryOp op ++ "=")]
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
  | .cast .. => "cast" | .binary .. => "binary operator" | .cond .. => "?:"
  | .assign _ none .. => "assignment" | .assign _ (some op) .. => s!"compound assignment {Syntax.Print.binaryOp op}="
  | .comma .. => "comma" | .vaArg .. => "va_arg" | .offsetof .. => "offsetof"
  | .typesCompatible .. => "__builtin_types_compatible_p" | .extension .. => "__extension__"
  | .realImag .. => "__real__/__imag__" | .labelAddr .. => "&&label" | .paren .. => "parentheses"

/-! ## The typedef names a type was written with

At any depth (through pointers, arrays, functions' return and parameter
types, and the base of an atomic type, `T * _Atomic`): not below a typedef
name, whose type's own names were written in the typedef's declaration
(which keeps them), so that the walk is as long as the type as written, not
as its tree (a chain of typedefs can make that exponentially larger,
tests/emitc/progs/typedef_chains.c). A type without typedef names can
share its parts all the same (`__typeof__` of a function pointer as its
result and its parameter, #526): each function type is walked once, its
names then found in a memo of the function types met, by their address in
memory (`withPtrAddr`, as `Ast.TypeMemo`), each entry proved to be the
names of its type (`typedefNamesF`). The names are each kept once, in the
order of their first occurrence; only which names occur is read. -/

/-- `acc` (with its set `seen`), then the names of `ns` it does not have. -/
def addNewNames (acc : Array String × Std.HashSet String) (ns : Array String) :
    Array String × Std.HashSet String :=
  ns.foldl (init := acc) fun (a, s) n => if s.contains n then (a, s) else (a.push n, s.insert n)

mutual
/-- The typedef names of a type (the section's doc). -/
def typedefNamesQ : QualType → Array String
  | .mk _ _ (some n) => #[n]
  | .mk t _ none => typedefNamesT t
def typedefNamesT : CType → Array String
  | .pointer q | .array q _ => typedefNamesQ q
  | .function f => typedefNamesF f
  | .atomic b _ _ => typedefNamesT b
  | _ => #[]
def typedefNamesF : Ast.FunType → Array String
  | .mk r ps _ _ => let ns := typedefNamesQ r; typedefNamesL (ns, Std.HashSet.ofArray ns) ps
def typedefNamesL (acc : Array String × Std.HashSet String) : List QualType → Array String
  | [] => acc.1
  | p :: ps => typedefNamesL (addNewNames acc (typedefNamesQ p)) ps
end

/-- The memo of the function types met (`typedefNames`), by their address. -/
abbrev NamesMemo := Std.HashMap UInt64 (Σ f : Ast.FunType, { ns : Array String // ns = typedefNamesF f })

instance : Inhabited (Squash NamesMemo) := ⟨Squash.mk {}⟩
instance (ns : Array String) : Inhabited { x : Array String // x = ns } := ⟨⟨ns, rfl⟩⟩
instance (ns : Array String) : Subsingleton { x : Array String // x = ns } :=
  ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ => Subtype.ext (hx.trans hy.symm)⟩

/-- Whether two function types are the same value in memory, with the
structural comparison the proof needs as the fallback (not taken: an entry
is found under the key of its own address, and the memo keeps it alive). -/
def sameF (a b : Ast.FunType) : Bool :=
  withPtrEq a b (fun _ => Ast.FunType.beqS a b) (fun h => h ▸ (Ast.FunType.beqS_iff a a).2 rfl)

theorem sameF_eq {a b : Ast.FunType} (h : sameF a b = true) : a = b := by
  simp only [sameF, withPtrEq] at h
  exact (Ast.FunType.beqS_iff a b).1 h

mutual
/-- `typedefNamesQ q`, through the memo `M`, and the memo with the function
types below `q`. -/
partial def namesQM (M : NamesMemo) : (q : QualType) →
    Squash NamesMemo × { ns : Array String // ns = typedefNamesQ q }
  | .mk _ _ (some n) => (Squash.mk M, ⟨#[n], by simp [typedefNamesQ]⟩)
  | .mk t _ none => let (M', r) := namesTM M t; (M', ⟨r.1, by simp [typedefNamesQ, r.2]⟩)

partial def namesTM (M : NamesMemo) : (t : CType) →
    Squash NamesMemo × { ns : Array String // ns = typedefNamesT t }
  | .pointer q => let (M', r) := namesQM M q; (M', ⟨r.1, by simp [typedefNamesT, r.2]⟩)
  | .array q _ => let (M', r) := namesQM M q; (M', ⟨r.1, by simp [typedefNamesT, r.2]⟩)
  | .atomic b _ _ => let (M', r) := namesTM M b; (M', ⟨r.1, by simp [typedefNamesT, r.2]⟩)
  | .function f => let (M', r) := namesFM M f; (M', ⟨r.1, by simp [typedefNamesT, r.2]⟩)
  | .void => (Squash.mk M, ⟨#[], by simp [typedefNamesT]⟩)
  | .int _ => (Squash.mk M, ⟨#[], by simp [typedefNamesT]⟩)
  | .enum _ => (Squash.mk M, ⟨#[], by simp [typedefNamesT]⟩)
  | .float _ => (Squash.mk M, ⟨#[], by simp [typedefNamesT]⟩)
  | .complex _ => (Squash.mk M, ⟨#[], by simp [typedefNamesT]⟩)
  | .composite _ => (Squash.mk M, ⟨#[], by simp [typedefNamesT]⟩)
  | .nullptr => (Squash.mk M, ⟨#[], by simp [typedefNamesT]⟩)

/-- `typedefNamesF f`, looked up in the memo `M` by `f`'s address, or found
and recorded. -/
partial def namesFM (M : NamesMemo) (f : Ast.FunType) :
    Squash NamesMemo × { ns : Array String // ns = typedefNamesF f } :=
  withPtrAddr f (fun u =>
    -- (The address without its alignment bits, as `Ast.TypeMemo.key`.)
    let k := u.toUInt64 >>> 3
    match M[k]? with
    | some ⟨e, r⟩ =>
      if hs : sameF e f then (Squash.mk M, ⟨r.1, by rw [r.2, sameF_eq hs]⟩) else namesFNew M f
    | none =>
      let (M', r) := namesFNew M f
      (Squash.lift M' fun M'' => Squash.mk (M''.insert k ⟨f, r⟩), r))
    (fun _ _ => Subsingleton.elim _ _)

/-- `typedefNamesF f`, from its result's and parameters' names. -/
partial def namesFNew (M : NamesMemo) : (f : Ast.FunType) →
    Squash NamesMemo × { ns : Array String // ns = typedefNamesF f }
  | .mk r ps _ _ =>
    let (M', rr) := namesQM M r
    let (M'', l) := namesLM M' (rr.1, Std.HashSet.ofArray rr.1) ps
    (M'', ⟨l.1, by simp [typedefNamesF, l.2, rr.2]⟩)

partial def namesLM (M : Squash NamesMemo) (acc : Array String × Std.HashSet String) :
    (ps : List QualType) → Squash NamesMemo × { ns : Array String // ns = typedefNamesL acc ps }
  | [] => (M, ⟨acc.1, by simp [typedefNamesL]⟩)
  | p :: ps =>
    Squash.lift M (fun M0 =>
      let (M1, rp) := namesQM M0 p
      let (M2, l) := namesLM M1 (addNewNames acc rp.1) ps
      ((M2, ⟨l.1, by simp [typedefNamesL, l.2, rp.2]⟩) :
        Squash NamesMemo × { ns : Array String // ns = typedefNamesL acc (p :: ps) }))
end

/-- `typedefNamesQ q`, through the memo `M` (`namesQM`): one memo for every
type of the program (`Index.namesOf`), so that a function type shared by
several declarations' types is walked once, not once for each (#539). -/
def namesQS (M : Squash NamesMemo) (q : QualType) :
    Squash NamesMemo × { ns : Array String // ns = typedefNamesQ q } :=
  Squash.lift M fun M0 => namesQM M0 q

/-! ## The types at the places of the types the source writes

A typedef name is checked at its place in the type it is written in (#521):
the type a declaration's specifiers give is found by following its
declarator through the tree's type (`View.ptr`, `View.arr`, `View.ret`,
`View.param`), so that `_Atomic (T (*)(T))` needs `T` both as the result and
as the parameter of the function type, and `void f (T, U)` does not pass
for a tree of `void f (U, T)`. -/

/-- A type of the tree at the place of a type the source writes. A typedef
name written there must be its `written` name, or `alt`, the name this
declaration was written with there (`Ast.DeclLoc.spelling`), which the
entity's type, composed from all its declarations, need not have. -/
structure View where
  q : QualType
  alt : Option String := none
  /-- For a declared function's type, the names its declaration was written
  with, for those of its result and parameters (`Ast.Spelling`). -/
  spelling : Option Ast.Spelling := none
  /-- A parameter's type, adjusted (C11 6.7.6.3p7–8): an array declarator
  there gives a pointer, and a function declarator a pointer to the
  function. -/
  adjusted : Bool := false
  /-- Whether `q` is the type as written at this place, rather than one
  composed from several declarations (`Ast.DeclLoc`) of the entity, whose
  typedef names may be another declaration's. -/
  exact : Bool := true
  /-- Whether `alt` is the declaration's own name at this place, as its
  spelling records it (`Ast.DeclLoc.spelling`: none when it was written
  without one). For a type composed from several declarations, only that
  tells which name this one was written with (`void f (T); void f
  (int);`). -/
  spelt : Bool := false
  /-- Whether `q` is a whole type of the tree (an entity's, a node's, a
  function's result or parameter), whose own qualifiers some places drop
  (a cast's result, a parameter in the function type, a function's
  result), rather than a type inside one, which has those its declarator
  wrote (`int *const *p`). -/
  outer : Bool := true
  /-- Whether this place is a pointer's target, where a variable length
  array may be incomplete in the tree: a cast in the initialiser of an
  object with static storage, whose bounds are not evaluated, is to the
  type with them so (`Elab.staticVMType?`). -/
  pointee : Bool := false
  deriving Inhabited

namespace View

def ofType (q : QualType) : View := { q }

def has (v : View) (n : String) : Bool :=
  if v.spelt && !v.exact then v.alt == some n else v.q.written == some n || v.alt == some n

/-- `q`, or the base of an atomic `q` (`T * _Atomic p`). -/
def unatomic : QualType → QualType
  | .mk (.atomic b _ _) _ _ => .mk b {} none
  | q => q

def pointee? (q : QualType) : Option QualType :=
  match unatomic q with
  | .mk (.pointer p) _ _ => some p
  | _ => none

/-- Whether the type at this place was written as a typedef name, so that
a declarator there (a pointer, an array, a function) cannot be the one
that gave it: the derivations inside it were written in the typedef's
declaration (`typedef T *P;`), and a typedef name in them is not one the
source wrote here (#521 review: `sizeof (T *)` does not pass for a tree's
`sizeof (P)`). For a type composed from several declarations, only the
typedef name this declaration was written with (`alt`) tells. -/
def named (v : View) : Bool := v.alt.isSome || (v.exact && v.q.written.isSome)

/-- The view of the type `q` at a place inside the type of `v`. Inside a
type composed from several declarations, the declaration's spelling
records no name (`Ast.Spelling` has the outermost ones only), so none
passes there (`spelt` without `alt`): the declaration's own type, as
written, is its `WrittenPart.declaredType` (#524). -/
def inside (v : View) (q : QualType) : View := { q, exact := v.exact, spelt := !v.exact, outer := false }

/-- The type a pointer declarator points to. -/
def ptr (v : View) : Option View :=
  if v.named then none else (pointee? v.q).map fun q => { v.inside q with pointee := true }

/-- The element type of an array declarator (the pointee, for a parameter's). -/
def arr (v : View) : Option View :=
  if v.adjusted then v.ptr else
  if v.named then none else
  match unatomic v.q with
  | .mk (.array p _) _ _ => some (v.inside p)
  | _ => none

/-- The function type of a function declarator (the pointee, for a
parameter's), with the spelling of the declaration. -/
def fn? (v : View) : Option (Ast.FunType × Option Ast.Spelling) :=
  if v.named then none else
  let q? := if v.adjusted then pointee? v.q else some v.q
  match q?.map unatomic with
  | some (.mk (.function f) _ _) => some (f, if v.adjusted then none else v.spelling)
  | _ => none

/-- The result type of a function declarator. -/
def ret (v : View) : Option View :=
  v.fn?.map fun (f, sp) => match f with
    | .mk r _ _ _ => { q := r, alt := sp.bind (·.ret), exact := v.exact, spelt := sp.isSome || !v.exact }

/-- The type of the parameter `i` of a function declarator. -/
def param (v : View) (i : Nat) : Option View :=
  v.fn?.bind fun (f, sp) => match f with
    | .mk _ ps _ _ => ps[i]?.map fun p =>
      { q := p, alt := sp.bind fun s => (s.params[i]?).join, adjusted := true, exact := v.exact,
        spelt := sp.isSome || !v.exact }

end View

/-- The types a node holds as written: its type, and its type operand. -/
def nodeTypes (e : Expr) : Array QualType :=
  let own := #[e.ty]
  match e.ownNode with
  | .sizeofType q .. | .alignofType q .. | .vlaSizeof q _ => own.push q
  | .offsetof q .. => own.push q
  | .compoundLit _ _ (some d) => own.push d.var.type
  | _ => own

/-- A span, as a key of the index's tables, with a hash that mixes its
token indices. (`Span`'s own hash is `Span.packed`, `first * 2 ^ 32 +
last`, which the hash map folds to `first ^^^ last` in its low bits: every
one-token span had the same bucket, which made the check quadratic, #521.) -/
structure Key where
  span : Span
  deriving BEq

instance : Hashable Key := ⟨fun k => mixHash (hash k.span.first) (hash k.span.last)⟩

instance : Coe Span Key := ⟨Key.mk⟩

/-- `xs` appended to the entry of `k` in `m`. -/
@[inline] def appendAt {κ α : Type} [BEq κ] [Hashable κ] (m : Std.HashMap κ (Array α)) (k : κ)
    (xs : Array α) : Std.HashMap κ (Array α) :=
  m.alter k fun
    | some ys => some (ys ++ xs)
    | none => some xs

/-- The kind of a `WrittenPart.text` by its owner and index (`text asm 0`,
an assembler name), which a construct may need beside `text`. -/
def textTag (owner : String) (index : Nat) : String := s!"text {owner} {index}"

/-- A designator as written, the tree's (`Designator`,
`OffsetofDesignator`) or the syntax tree's, as the check compares them
(#527): its span, its kind (`.name` with the member's name, `[]` or
`[...]`), and the spans of its expressions (an offsetof index
designator's is its node's `indices`'). -/
structure DesigKey where
  span : Span
  kind : String
  exprs : Array Span := #[]
  deriving BEq, Inhabited

def DesigKey.ofDesignator : Designator → DesigKey
  | .member n _ sp => { span := sp, kind := "." ++ n }
  | .index e _ sp => { span := sp, kind := "[]", exprs := #[e.span] }
  | .range lo hi _ _ sp => { span := sp, kind := "[...]", exprs := #[lo.span, hi.span] }

def DesigKey.ofSyntax : Syntax.Designator → DesigKey
  | .field l n => { span := .ofPair l.first l.last, kind := "." ++ n }
  | .index l x => { span := .ofPair l.first l.last, kind := "[]", exprs := #[spanOfLoc x.loc] }
  | .range l a b =>
    { span := .ofPair l.first l.last, kind := "[...]", exprs := #[spanOfLoc a.loc, spanOfLoc b.loc] }
where spanOfLoc (l : Loc) : Span := .ofPair l.first l.last

/-- An item of a braced list as written, as the check compares them
(#527): its designators, and the span of its initialiser (an expression's,
or the braces' of a list, or the compound literal's that GCC takes as
one), none for one without (`Init.none`, `Init.steps`). -/
structure ItemKey where
  designators : Array DesigKey
  init : Array Span
  /-- The item's span, and its designator list's (#530). -/
  span : Span := {}
  designatorList : Option Span := none
  deriving BEq, Inhabited

/-- The span of an item's initialiser (`ItemKey.init`): an expression's,
or a list's (that of the read of a compound literal that a later
designator overrides in part, for its split form, `Elab.splitWrittenForm`),
or the braces', or a compound literal's. -/
def initSpans : Init → Array Span
  | .expr e _ | .scalar e _ _ _ | .rangeValue _ e _ | .string e _ _ => #[e.span]
  | .list _ _ sp | .empty _ _ sp | .compound _ _ sp _ => if sp == {} then #[] else #[sp]
  | .none | .steps _ => #[]

def ItemKey.ofItem (it : InitItem) : ItemKey :=
  { designators := it.designators.map DesigKey.ofDesignator, init := initSpans it.init, span := it.span,
    designatorList := it.designatorList }

/-- The designators of `__builtin_offsetof` as written (`ExprNode.offsetof`),
each index designator with the span of its expression, the next of
`indices`. -/
def DesigKey.ofOffsetof (ds : Array OffsetofDesignator) (indices : Array Expr) : Array DesigKey := Id.run do
  let mut out := Array.mkEmpty ds.size
  let mut k := 0
  for d in ds do
    match d with
    | .member n _ sp => out := out.push { span := sp, kind := "." ++ n }
    | .index _ sp =>
      out := out.push { span := sp, kind := "[]", exprs := (indices[k]?.map (·.span)).toArray }
      k := k + 1
  return out

/-- The tag of a `for` statement (#527): the kind of its first clause,
whether it has a condition, and its step's span. -/
def forTag (init : String) (cond : Bool) (step : Option Span) : String :=
  s!"for init={init} cond={cond} step={(step.map fun s => s!"{s.first}-{s.last}").getD "none"}"

/-- A parameter declaration as written (`WrittenPart.param`). -/
structure ParamPart where
  name : Option String
  type : QualType
  adjusted : QualType
  isStatic : Bool

/-- What the tree has: the kinds of node at each span, the
types each holds as written (`nodeTypes`, and those of the written parts
with a span), the types of each entity declared at a position (`atPos`: an
object, a function, a parameter or a typedef name, by the position of its
identifier in each of its declarations, with the names that declaration
was spelt with, `Ast.DeclLoc.spelling`), and every typedef name written
anywhere in it (`names`).

(The tables are keyed by `Key`, whose hash mixes the token indices. Each
update takes the table out of the index before changing it, so that it is
not shared, and is changed in place.) -/
structure Index where
  tags : Std.HashMap Key (Array String) := {}
  types : Std.HashMap Key (Array QualType) := {}
  /-- The two types of each `__builtin_types_compatible_p` node, by span. -/
  compat : Std.HashMap Key (Array (QualType × QualType)) := {}
  /-- The types of the associations of each generic selection, by span. -/
  generics : Std.HashMap Key (Array (Array (Option QualType))) := {}
  atPos : Std.HashMap SrcPos (Array View) := {}
  /-- The names and types of the members of each member declaration, by
  the position its specifiers start at (`Ast.Member.declRange`). -/
  members : Std.HashMap SrcPos (Array (Option String × QualType)) := {}
  /-- The declared type of each block-scope static object of variably
  modified type (`Stmt.vmStatic`), by its symbol: its global has the type
  lowered. -/
  vmStatics : Std.HashMap String (Array QualType) := {}
  /-- The typedef names of the type that `mode` attributes replace, by the
  position of the last of them (`WrittenPart.modeBase`). -/
  modes : Std.HashMap SrcPos (Array String) := {}
  /-- The parameter declarations as written, by span
  (`WrittenPart.param`): the identifier, the type before the adjustment
  and after it, and whether its outermost array declarator has `static`. -/
  params : Std.HashMap Key (Array ParamPart) := {}
  /-- The type each declaration of an object or a function declares, as
  written, by its identifier's span (`WrittenPart.declaredType`). -/
  declTypes : Std.HashMap Key (Array View) := {}
  /-- The identifiers of the entities declared at each position (an
  object's, a function's, a parameter's, a typedef name's, by the
  position of its identifier in each of its declarations). -/
  declNames : Std.HashMap SrcPos (Array String) := {}
  /-- Every identifier of those (`declNames`): a name an atomic builtin's
  callee may be declared with, which hides the builtin (#477, #530). -/
  idents : Std.HashSet String := {}
  /-- The items of each braced list (`Init.list`, and empty braces), by the
  span of its braces: each one's designators and its initialiser's span
  (#527); and the designators of each `__builtin_offsetof` node, by its
  span. -/
  lists : Std.HashMap Key (Array (Array ItemKey)) := {}
  offsetofs : Std.HashMap Key (Array (Array DesigKey)) := {}
  /-- The spans of the sizes of the `Stmt.vlaBound` statements, by bound
  (the statement a `WrittenPart.boundAssign` is, #527). -/
  vlaBounds : Std.HashMap String (Array Span) := {}
  /-- The memo of the typedef names of the function types met so far
  (`namesQS`). -/
  namesMemo : Squash NamesMemo := Squash.mk {}
  /-- The texts of the `pragma` statements, and the operand counts (outputs
  and inputs) and whether basic, of the `asm` statements, by position
  (#527). -/
  pragmas : Std.HashMap SrcPos (Array String) := {}
  asms : Std.HashMap SrcPos (Array (Nat × Nat × Bool)) := {}
  /-- The first token of each `voidParam` of type `void` (#527). -/
  voidParams : Std.HashSet Nat := {}
  names : Std.HashSet String := {}

namespace Index

def addTag (ix : Index) (sp : Span) (t : String) : Index :=
  let m := ix.tags
  let ix := { ix with tags := {} }
  { ix with tags := appendAt m (Key.mk sp) #[t] }

def addNames (ix : Index) (ns : Array String) : Index :=
  if ns.isEmpty then ix else
  let s := ix.names
  let ix := { ix with names := {} }
  { ix with names := ns.foldl (·.insert ·) s }

/-- The typedef names a type was written with (`typedefNamesQ`, through
the index's memo, `namesQS`), each once. -/
def namesOf (ix : Index) (q : QualType) : Index × Array String :=
  let M := ix.namesMemo
  let ix := { ix with namesMemo := Squash.mk {} }
  let (M', r) := namesQS M q
  ({ ix with namesMemo := M' }, r.1)

def addType (ix : Index) (q : QualType) : Index :=
  let (ix, ns) := ix.namesOf q
  ix.addNames ns

/-- The types `vs` of the entity declared at `pos` (`atPos`). -/
def addAt (ix : Index) (pos : SrcPos) (vs : Array View) : Index :=
  let m := ix.atPos
  let ix := { ix with atPos := {} }
  { ix with atPos := appendAt m pos vs }

/-- The identifier `n` of an entity declared at `pos` (`declNames`). -/
def addName (ix : Index) (pos : SrcPos) (n : String) : Index :=
  let m := ix.declNames
  let ns := ix.idents
  let ix := { ix with declNames := {}, idents := {} }
  { ix with declNames := appendAt m pos #[n], idents := ns.insert n }

/-- An entity of type `q` declared at `pos` (a parameter's type adjusted,
`adjusted`), with its identifier `n`. -/
def addEntity (ix : Index) (pos : SrcPos) (q : QualType) (n : String) (adjusted : Bool := false) : Index :=
  ((ix.addType q).addAt pos #[{ q, adjusted }]).addName pos n

/-- The types `qs`, held as written by the node or part at `sp`: if they
have typedef names, or `always`, for a node or a part that a type name
types to, whose declarator's derivations are checked against them
(`derive`, #524). -/
def addTypes (ix : Index) (sp : Span) (qs : Array QualType) (always : Bool := false) : Index :=
  let (ix, ns) := qs.foldl (init := (ix, #[])) fun (ix, acc) q =>
    let (ix, ns) := ix.namesOf q
    (ix, acc ++ ns)
  if ns.isEmpty && !always then ix else
  let ix := ix.addNames ns
  let m := ix.types
  let ix := { ix with types := {} }
  { ix with types := appendAt m (Key.mk sp) qs }

/-- The designators of the items `items` of the braced list at `sp`
(`lists`). -/
def addList (ix : Index) (sp : Span) (items : Array InitItem) : Index :=
  let m := ix.lists
  let ix := { ix with lists := {} }
  { ix with lists := appendAt m (Key.mk sp) #[items.map ItemKey.ofItem] }

/-- `ix` with the tag `null WHAT` at `sp` if `s` is a null statement (the
branch or body `what` of the statement at `sp`, #527). -/
def nullTag (ix : Index) (sp : Span) (s : Stmt) (what : String) : Index :=
  if s matches .null then ix.addTag sp s!"null {what}" else ix

def typesAt (ix : Index) (l : Syntax.Loc) : Array QualType :=
  (ix.types[Key.mk (Span.ofPair l.first l.last)]?).getD #[]

/-- The spans of an initialiser's braced lists, empty braces and compound
literals (the expressions in it are the source traversal's). -/
partial def addInit (ix : Index) : Init → Index
  | .list items _ sp =>
    items.foldl (fun ix it => ix.addInit it.init) ((ix.addTag sp "initList").addList sp items)
  | .empty _ _ sp => (ix.addTag sp "initList").addList sp #[]
  | .compound q _ sp i => (ix.addTypes sp #[q] (always := true)).addTag sp "compoundLit" |>.addInit i
  | _ => ix

/-- The kinds of node a type name in an expression types to (`accepts`
of a cast, `sizeof`, `_Alignof`, a compound literal, `va_arg`), whose types
the index has whether they have typedef names or not (`addTypes`). -/
def typeNameTags : List String :=
  ["cast", "sizeofType", "alignofType", "vlaSizeof", "compoundLit", "staticCompoundLit", "vmTypeName",
   "unevaluatedBounds", "vaArg", "offsetof"]

/-- The tag of the operand of the `sizeof` or `__alignof__` (`op`) node
whose span is from token `first` to `last`, at the operand's span: so
that each operand is that of its own node (#530 review). -/
def operandTag (op : String) (first last : Nat) : String := s!"operand of {op} {first} {last}"

/-- The bounds without a name among `bs`, the operands of `typeof` of
variably modified type (`ExprNode.unevaluatedBounds`), tagged as such
(#530). -/
def typeofBounds (ix : Index) (bs : Array (String × Expr)) : Index :=
  bs.foldl (fun ix (b, x) => if b.isEmpty then ix.addTag x.span "typeofOperand" else ix) ix

def addExpr (ix : Index) (e : Expr) : Index :=
  let sp := e.span
  let t := tag e.ownNode
  let ix := ix.addTag sp t
  -- (A compound assignment's operator, #530.)
  let ix := match compoundOp? e.ownNode with
    | some op => ix.addTag sp (opTag op)
    | none => ix
  let ix := ix.addTypes sp (nodeTypes e) (always := typeNameTags.contains t)
  match e.ownNode with
  | .paren _ inner =>
    -- The pairs inside the outermost one.
    (List.range inner).foldl (fun ix i =>
      ix.addTag (.ofPair (sp.first + i + 1) (sp.last - (i + 1))) "paren") ix
  | .compoundLit _ init _ => ix.addInit init
  -- (A statement expression's value is its last expression statement.)
  | .stmtExpr _ _ (some v) =>
    let ix := ix.addTag v.span "exprStmt"
    match v.ownNode with
    | .stmtExprValue x _ _ => ix.addTag x.span "exprStmt"
    | _ => ix
  | .offsetof _ ds xs _ =>
    let m := ix.offsetofs
    let ix := { ix with offsetofs := {} }
    { ix with offsetofs := appendAt m (Key.mk sp) #[DesigKey.ofOffsetof ds xs] }
  | .calleeWrappers ws _ => ws.foldl (fun ix (op, s) => ix.addTag s op) ix
  -- (The operand of `sizeof` and `__alignof__` at its span, and a builtin
  -- call by its name, #530.)
  -- (Each with the span of its own node, `operandTag`.)
  | .sizeofExpr x _ | .vlaSizeofExpr x _ _ => ix.addTag x.span (operandTag "sizeof" sp.first sp.last)
  | .alignofExpr x _ => ix.addTag x.span (operandTag "__alignof__" sp.first sp.last)
  | .enumConst n _ => ix.addTag sp s!"enumConst {n}"
  | .builtinCall n .. => ix.addTag sp s!"builtinCall {n}"
  -- (The operand of a `typeof` of variably modified type in a type name
  -- that is not evaluated, a bound without a name, #530.)
  | .unevaluatedBounds bs _ => typeofBounds ix bs
  | .typesCompatible a b ab bb .. =>
    let ix := typeofBounds (typeofBounds ix ab) bb
    let ix := (ix.addType a).addType b
    let m := ix.compat
    let ix := { ix with compat := {} }
    { ix with compat := appendAt m (Key.mk sp) #[(a, b)] }
  | .generic _ _ ts _ _ =>
    let ix := ts.foldl (fun ix t => match t with | some q => ix.addType q | none => ix) ix
    let m := ix.generics
    let ix := { ix with generics := {} }
    { ix with generics := appendAt m (Key.mk sp) #[ts] }
  | _ => ix

def addStmt (ix : Index) (s : Stmt) : Index :=
  match s with
  | .initObject _ q init => (ix.addType q).addInit init
  | .vmStatic sym q =>
    let ix := ix.addType q
    let m := ix.vmStatics
    let ix := { ix with vmStatics := {} }
    { ix with vmStatics := appendAt m sym #[q] }
  | .typedef _ q | .vlaObject _ q _ _ _ => ix.addType q
  | .declare d => ix.addEntity d.var.loc d.var.type d.var.source
  -- (A statement by the span of its expression, its condition or the
  -- first of a `for` statement's condition and step: an `if` with or
  -- without its `else`, and each branch or body that is a null
  -- statement, #527.)
  | .ite c t e =>
    let ix := ix.addTag c.span (if e.isSome then "if-else" else "if")
    let ix := ix.nullTag c.span t "then"
    match e with
    | some e => ix.nullTag c.span e "else"
    | none => ix
  | .while c b => (ix.addTag c.span "while").nullTag c.span b "body"
  | .doWhile b c => (ix.addTag c.span "do").nullTag c.span b "body"
  | .switch e b => (ix.addTag e.span "switch").nullTag e.span b "body"
  | .for c st b i =>
    let k := forTag (match i with | .none => "none" | .expr => "expr" | .decl _ => "decl") c.isSome
      (st.map (·.span))
    match c, st with
    | some x, _ | none, some x => (ix.addTag x.span k).nullTag x.span b "body"
    | none, none => ix
  | .ret (some e) => ix.addTag e.span "return"
  | .expr e => ix.addTag e.span "exprStmt"
  | .computedGoto e => ix.addTag e.span "computedGoto"
  -- (An evaluated operand of `typeof`, #530.)
  | .typeofOperand x _ => ix.addTag x.span "typeofOperand"
  | .vlaBound u size _ =>
    let m := ix.vlaBounds
    let ix := { ix with vlaBounds := {} }
    { ix with vlaBounds := appendAt m u #[size.span] }
  | .pragma p =>
    let m := ix.pragmas
    let ix := { ix with pragmas := {} }
    { ix with pragmas := appendAt m p.loc #[p.text] }
  | .asm info outs ins =>
    let m := ix.asms
    let ix := { ix with asms := {} }
    { ix with asms := appendAt m info.loc #[(outs.size, ins.size, info.basic)] }
  | _ => ix

def expr (ix : Index) (e : Expr) : Index := foldSrcE addExpr addStmt ix e
def stmt (ix : Index) (s : Stmt) : Index := foldSrcS addExpr addStmt ix s
def init (ix : Index) (i : Init) : Index := (foldSrcInit addExpr addStmt ix i).addInit i

/-- An operand of `typeof` not evaluated (`FunctionBody.typeofOperands`),
tagged as one at its span (#530). -/
def typeofOperand (ix : Index) (e : Expr) : Index := (ix.expr e).addTag e.span "typeofOperand"

/-- A constant expression, the size of an array declarator of fixed length
tagged as one at its span (#530). -/
def constExpr (ix : Index) (c : ConstExpr) : Index :=
  let ix := ix.expr c.expr
  if c.site == .arrayBound then ix.addTag c.expr.span "arrayBound" else ix

def part (ix : Index) : WrittenPart → Index
  | .prototypeBound b x _ _ =>
    let ix := ix.expr x
    -- (A bound without a name is the operand of a `typeof`, #530.)
    if b.isEmpty then ix.addTag x.span "typeofOperand" else ix
  | .prototypeParams _ ps _ => ps.foldl (fun ix (_, q) => ix.addType q) ix
  | .boundSize b x =>
    let ix := ix.expr x
    if b.isEmpty then ix.addTag x.span "typeofOperand" else ix
  | .attrExpr _ _ x _ => ix.expr x
  | .attrName _ _ _ ws _ sp =>
    ws.foldl (fun ix (op, s) => ix.addTag s op) (ix.addTag sp "attrName")
  | .star _ sp => ix.addTag sp "star"
  | .vlaDeclarator _ _ sp => ix.addTag sp "vlaDeclarator"
  | .typeofType _ q _ sp => (ix.addTypes sp #[q] (always := true)).addTag sp "typeofType"
  | .atomicBase q _ sp => (ix.addTypes sp #[q] (always := true)).addTag sp "atomicBase"
  | .voidParam q _ sp =>
    -- (Of type `void`, #527.)
    if q.ty matches .void then
      let ix := (ix.addTypes sp #[q] (always := true)).addTag sp "voidParam"
      let s := ix.voidParams
      let ix := { ix with voidParams := {} }
      { ix with voidParams := s.insert sp.first }
    else (ix.addTypes sp #[q] (always := true)).addTag sp "voidParam (not void)"
  | .modeBase q pos sp =>
    let (ix, ns) := ix.namesOf q
    let ix := (ix.addNames ns).addTag sp "modeBase"
    let m := ix.modes
    let ix := { ix with modes := {} }
    { ix with modes := appendAt m pos ns }
  | .text owner i _ _ sp =>
    -- (And by its owner and index: `textTag`.)
    (ix.addTag sp "text").addTag sp (textTag owner i)
  -- (An expression statement, when a `Stmt.vlaBound` of its bound sets
  -- it from a size inside it: not one of a comma expression,
  -- `vlaBoundExpr`, #527.)
  | .boundAssign b ws _ sp =>
    let st := ((ix.vlaBounds[b]?).getD #[]).any fun s => sp.first ≤ s.first && s.last ≤ sp.last && s != {}
    ws.foldl (fun ix (k, s) => ix.addTag s k) (if st then ix.addTag sp "exprStmt" else ix)
  | .typeName n q pos sp =>
    -- (A typedef's is at its identifier's position.)
    let ix := ((ix.addTypes sp #[q] (always := true)).addTag sp "typeName").addAt pos #[.ofType q]
    match n with
    | some n => ix.addName pos n
    | none => ix
  | .parens sps => sps.foldl (fun ix s => ix.addTag s "paren") ix
  | .declaredType q _ sp =>
    -- (The declaration's own type, at its identifier: `View.inside`.)
    let ix := (ix.addType q).addTag sp "declaredType"
    let m := ix.declTypes
    let ix := { ix with declTypes := {} }
    { ix with declTypes := appendAt m (Key.mk sp) #[.ofType q] }
  | .param n q a st _ sp =>
    let ix := ((ix.addType q).addType a).addTag sp "param"
    let m := ix.params
    let ix := { ix with params := {} }
    { ix with params := appendAt m (Key.mk sp) #[{ name := n, type := q, adjusted := a, isStatic := st }] }

/-- The entity of type `q` declared at each of `ls`, with the typedef
names each declaration was spelt with (`Ast.DeclLoc.spelling`: a
function's type has none of its own, `F f;` with `typedef int F (void)`),
and the types `more` (a block-scope static object's declared type). -/
def declared (ix : Index) (n : String) (q : QualType) (ls : Array Ast.DeclLoc) (more : Array QualType := #[]) :
    Index :=
  let ix := more.foldl addType (ix.addType q)
  ls.foldl (init := ix) fun ix l =>
    let ix := ix.addName l.loc n
    let sp := l.spelling
    let ix := ix.addNames (sp.type.toArray ++ sp.ret.toArray ++ sp.params.filterMap id)
    -- (The type of an entity declared more than once is composed from
    -- its declarations: `View.named`.)
    ix.addAt l.loc (#[{ q, alt := sp.type, spelling := some sp, exact := ls.size ≤ 1, spelt := true }] ++ more.map .ofType)

def function (ix : Index) (d : FunctionDecl) : Index :=
  let ix := ix.declared d.name (.ofType (.function d.type)) d.declLocs
  match d.body with
  | none => ix
  | some b =>
    let ix := b.params.foldl (fun ix p =>
      (ix.addEntity p.var.loc p.var.type p.var.source (adjusted := true)).addEntity p.var.loc p.incoming
        p.var.source (adjusted := true)) ix
    let ix := ix.addType b.ret
    let ix := ix.stmt b.body
    let ix := b.typeofOperands.foldl typeofOperand ix
    let ix := b.constExprs.foldl constExpr ix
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
        let ms := ix.members
        ix := { ix with members := {} }
        ix := { ix with members := appendAt ms r.start #[(m.name, m.type)] }
  for i in t.globalInits ++ t.sharedGlobalInits ++ t.sourceOnly.globalInits do ix := ix.staticInit i
  for d in t.functions ++ t.sharedFunctions ++ t.sourceOnly.functions ++ t.replacedFunctions do
    ix := ix.function d
  -- (After the functions, whose `vmStatic` statements give the declared
  -- types of their objects.)
  for g in t.globals ++ t.sharedGlobals ++ t.sourceOnly.globals do
    ix := ix.declared g.name g.type g.declLocs ((ix.vmStatics[g.symbol]?).getD #[])
  for v in t.sourceOnly.locals do ix := ix.addEntity v.loc v.type v.source
  ix := t.typeofOperands.foldl typeofOperand ix
  ix := t.constExprs.foldl constExpr ix
  ix := t.writtenParts.foldl part ix
  return ix

def has (ix : Index) (first last : Nat) (ok : String → Bool) : Bool :=
  match ix.tags[Key.mk (Span.ofPair first last)]? with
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
`alloc_align`, `malloc`'s arguments and `assume`'s as
`WrittenPart.attrExpr` and `attrName`, `mode`'s as an `attrName`, and the
string arguments of the attributes typing reads as strings
(`WrittenPart.text`). -/
def keptAttrs : List String :=
  ["aligned", "alloc_size", "alloc_align", "malloc", "mode", "assume", "section", "alias", "visibility",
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

abbrev M := ReaderT Ctx (StateM Report)

def exclude (what : String) : M Unit :=
  modify fun r => { r with excluded := r.excluded.alter what fun
    | some n => some (n + 1)
    | none => some 1 }

def gap (kind : String) (l : Loc) : M Unit := do
  let c := (← read).context
  let found := ((← read).ix.tags[Key.mk (Span.ofPair l.first l.last)]?).getD #[]
  modify fun r => { r with gaps := r.gaps.push { kind, context := c, loc := l, found } }

def count : M Unit := modify fun r => { r with checked := r.checked + 1 }

def checkSpan (kind : String) (l : Loc) (ok : String → Bool) : M Unit := do
  count
  if !(← read).ix.has l.first l.last ok then gap kind l

def within (c : String) (x : M Unit) : M Unit :=
  withReader (fun r => { r with context := c }) x

/-- The typedef names written in a type name's specifiers (not those in
the expressions inside it, nor in its parameters, which are checked at
their own places). -/
partial def typedefNamesOfSpecs (specs : Array Syntax.DeclSpec) : Array (String × Loc) :=
  specs.foldl (init := #[]) fun acc s => match s with
    | .type (.typedefName l n) => acc.push (n, l)
    | _ => acc

/-- The kind of a designator, as the report names it. -/
def designatorKind : Syntax.Designator → String
  | .field .. => "member designator"
  | .index .. => "index designator"
  | .range .. => "range designator"

/-- The spans of `e` and of the expressions inside the parentheses around
it, outermost first. -/
partial def parenSpans (e : Syntax.Expr) : Array Span :=
  let sp := Span.ofPair e.loc.first e.loc.last
  match e with
  | .paren _ x => #[sp] ++ parenSpans x
  | _ => #[sp]

/-- Whether a callee is an identifier, inside parentheses, `&` and `*`. -/
partial def calleeIdent : Syntax.Expr → Bool
  | .ident .. => true
  | .paren _ x | .unary _ .addrOf x | .unary _ .deref x => calleeIdent x
  | _ => false

/-- Whether an attribute is `mode`. -/
def isMode (a : Syntax.Attribute) : Bool := match a with
  | .mk _ _ n _ _ => normAttr n == "mode"

/-- Whether an attribute is GNU `assume` (`__attribute__((assume (e)))`,
`[[gnu::assume (e)]]`), whose argument typing keeps (#520). -/
def isGnuAssume (a : Syntax.Attribute) : Bool := match a with
  | .mk _ ns n _ std => normAttr n == "assume" && (!std || ns == some "gnu" || ns == some "__gnu__")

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

/-- Whether a direct declarator is an identifier, inside parentheses
(`f`, `(f)`, `((f))`). -/
partial def isName : Syntax.DirectDecl → Bool
  | .name .. => true
  | .paren _ _ (.mk ptrs dd) => ptrs.isEmpty && isName dd
  | _ => false

/-- The identifier list of a function definition's declarator (K&R): that
of the function declarator applied to its identifier, which parentheses
may enclose (`int (f) (x) int x; { ... }`). -/
partial def identListOf : Syntax.Declarator → Array (Loc × String)
  | .mk _ dd => go dd
where
  go : Syntax.DirectDecl → Array (Loc × String)
    | .func _ inner (.identList ns) _ => if isName inner then ns else go inner
    | .func _ inner _ _ | .array _ inner _ _ _ _ => go inner
    | .paren _ _ d => identListOf d
    | .name .. | .abstract => #[]

/-- The derivation of a declarator nearest its identifier, the last one
its type is made with (`int *a[2]` is an array, `int (*a)[2]` a
pointer): `pointer`, `array` (with whether its brackets have `static`) or
`function`; none for a declarator that is an identifier or nothing. -/
inductive Derivation where
  | pointer
  | array (isStatic : Bool)
  | function
  deriving BEq

partial def outerDerivation : Syntax.Declarator → Option Derivation
  | .mk ptrs dd => (go dd).orElse fun _ => if ptrs.isEmpty then none else some .pointer
where
  go : Syntax.DirectDecl → Option Derivation
    | .name .. | .abstract => none
    | .paren _ _ d => outerDerivation d
    | .array _ inner _ st _ _ => (go inner).orElse fun _ => some (.array st)
    | .func _ inner _ _ => (go inner).orElse fun _ => some .function

/-- The qualifiers of the derivation of a declarator nearest its
identifier (`outerDerivation`): of a pointer, those after its `*`; of an
array, those in its brackets; of a function, none; none when it has no
derivation (the specifiers' are the type's). -/
partial def outerQuals : Syntax.Declarator → Option (Array Syntax.TypeQual)
  | .mk ptrs dd => (go dd).orElse fun _ => ptrs.back?.map fun (.mk _ qs _) => qs
where
  go : Syntax.DirectDecl → Option (Array Syntax.TypeQual)
    | .name .. | .abstract => none
    | .paren _ _ d => outerQuals d
    | .array _ inner qs _ _ _ => (go inner).orElse fun _ => some qs
    | .func _ inner _ _ => (go inner).orElse fun _ => some #[]

/-- The qualifiers of the type `q`, or of its innermost element, for an
array (whose qualifiers are its elements'). -/
partial def declaredQuals (q : QualType) : Ast.Quals :=
  match q.ty with
  | .array e _ => declaredQuals e
  | _ => q.quals

/-- The derivation of the type `q` (`outerDerivation`), with `isStatic`
for an array; none for a type of another kind, and for a type written as
a typedef name (whose derivations its declaration wrote). -/
def typeDerivation (q : QualType) (isStatic : Bool) : Option Derivation :=
  if q.written.isSome then none else
  match q.ty with
  | .pointer _ => some .pointer
  | .atomic (.pointer _) _ _ => some .pointer
  | .array .. => some (.array isStatic)
  | .function _ => some .function
  | _ => none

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

/-- The types of the entity a declarator declares, found at its
identifier's position, and the type its declaration declares, as written,
at its identifier's span (`WrittenPart.declaredType`). -/
def entityViews (ix : Index) (d : Syntax.Declarator) : Option (Array View) :=
  (declName? d).bind fun l =>
    match ix.atPos[l.pos]?, ix.declTypes[Key.mk (Span.ofPair l.first l.last)]? with
    | some a, some b => some (a ++ b)
    | a, b => a.orElse fun _ => b

/-- The identifier a declarator declares, if it has one: the tree must
have an entity with that identifier declared at its position (an object,
a function, a parameter, a typedef's `typeName`, `Index.declNames`), or
`found`, for one the caller finds otherwise (a member by its name, #524).
In an argument of `assume`, whose declarations the entities do not get
(`WrittenPart.declaredType`), its `declaredType` part at the identifier's
span. -/
def declaredName (d : Syntax.Declarator) (found : Option Bool := none) : M Unit := do
  if let some l := declName? d then
    count
    let ix := (← read).ix
    let n := (declIdent? d).getD ""
    let assume := (← read).context == "attribute 'assume'"
    let ok := match found with
      | some b => b
      | none => ((ix.declNames[l.pos]?).getD #[]).contains n ||
        (assume && ix.has l.first l.last (· == "declaredType"))
    if !ok then gap s!"declared identifier '{n}'" l

/-- The innermost element type of an array type `q`, whose qualifiers are
the array's (C11 6.7.3p9); `q` itself for another. -/
partial def innermost (q : QualType) : QualType :=
  match q.ty with
  | .array e _ => innermost e
  | _ => q

/-- Whether the qualifiers `qs` written for a derivation are those of the
type `q` there (an `_Atomic` one making it atomic): `exact`, all of them
and no others, for a pointer, or else at least those, for the type the
specifiers give, which a typedef name may qualify too (of an array type
written as a typedef name or `typeof`, its elements'). -/
def qualsAre (q : QualType) (qs : Array Syntax.TypeQual) (exact : Bool) : Bool :=
  let w : Syntax.TypeQual → Bool := (qs.contains ·)
  if exact then
    w .const == q.quals.const && w .volatile == q.quals.volatile && w .restrict == q.quals.restrict &&
      w .atomic == (q.ty matches .atomic ..)
  else
    let q := innermost q
    (!w .const || q.quals.const) && (!w .volatile || q.quals.volatile) &&
      (!w .restrict || q.quals.restrict) && (!w .atomic || (q.ty matches .atomic ..))

/-- Whether a parameter type list is a sole `void` parameter, which gives
no parameters (C11 6.7.6.3p10): `(void)`; `(V)`, with `typedef void V;`,
which has its `voidParam` part; or one of `typeof` without a declarator and
without its `param` part (`(__typeof__ (void))`), which typing keeps for
every other (`WrittenPart.param`). -/
def soleVoid (ix : Index) (ps : Array Syntax.ParamDecl) (variadic : Bool) : Bool :=
  match ps, variadic with
  | #[.mk pl specs (.mk #[] .abstract) _], false =>
    specs.all (fun s => s matches .type (.base _ .void) | .attr _) ||
      ix.has pl.first pl.last (· == "voidParam") ||
      (specs.any (fun s => s matches .type (.typeofType ..) | .type (.typeofExpr ..)) &&
        !ix.has pl.first pl.last (· == "param"))
  | _, _ => false

/-- Whether `a` is what the adjustment makes of a parameter's type `q`
(C11 6.7.6.3p7–8): a pointer for an array (an atomic one with `_Atomic`
in the brackets, `atomic`) or a function, and of `q`'s kind otherwise
(but for `mode`, which may change an integer or a floating type). -/
def adjustedOk (q a : QualType) (atomic : Bool) : Bool :=
  match q.ty, a.ty with
  | .array _ _, .pointer _ => !atomic
  | .array _ _, .atomic (.pointer _) _ _ => atomic
  | .function _, .pointer p => (p.ty matches .function _)
  | .array _ _, _ | .function _, _ => false
  | .pointer _, t => (t matches .pointer _)
  | .atomic (.pointer _) _ _, t => (t matches .atomic (.pointer _) _ _)
  | .composite c, t => t == .composite c
  | _, t => !(t matches .pointer _ | .array .. | .function _ | .composite _)

/-- The kind of a typedef name not kept in a declaration. -/
def inDecl (n : String) : String := s!"typedef name '{n}'"
/-- The kind of a typedef name not kept in a type name. -/
def inTypeName (n : String) : String := s!"typedef name '{n}' in a type name"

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
  -- the node with the expression's span holds, at their places.
  let span := Key.mk (Span.ofPair l.first l.last)
  let views := ((ix.types[span]?).getD #[]).map View.ofType
  let typeName (tn : Syntax.TypeName) : M Unit := typeNameIn tn views
  match e with
  -- (An enumeration constant by its name, #530 review: so that an array
  -- bound of fixed length is not one of another constant, `int a[k]` for
  -- `int a[n]`.)
  | .ident _ n =>
    if ix.has l.first l.last (· == "enumConst") then
      checkSpan s!"enumeration constant '{n}'" l (· == s!"enumConst {n}")
  | .int .. | .float .. | .char .. | .string .. | .bool .. | .nullptr .. | .labelAddr .. => pure ()
  | .generic _ c as =>
    expr c
    -- (Each association's type name against that association's type.)
    let ts := (ix.generics[span]?).getD #[]
    for h : i in [0:as.size] do
      let .mk _ t x := as[i]
      if let some t := t then
        typeNameIn t (ts.filterMap fun a => ((a[i]?).join).map View.ofType)
      expr x
  | .stmtExpr _ s => stmt s
  | .index _ a b => expr a; expr b
  | .call cl fn args =>
    -- (An atomic builtin's call: its own node, which names it, #530; or,
    -- where a declaration of the name hides the builtin, #477, a call
    -- whose callee is the variable that declaration declares, at the
    -- identifier's span, which a builtin's call has none of.)
    if let some (il, n) := atomicCallee? fn then
      let hidden := ix.idents.contains n && ix.has cl.first cl.last (· == "call") &&
        ix.has il.first il.last (· == "var")
      if !hidden then checkSpan s!"atomic builtin call '{n}'" cl (· == s!"builtinCall {n}")
    if skipCallee then calleeParens fn else expr fn
    for a in args do expr a
  | .member _ x _ | .arrow _ x _ | .postInc _ x | .postDec _ x | .unary _ _ x
  | .extension _ x | .realImag _ _ x | .paren _ x => expr x
  -- (The operand itself, as the node's operand, #530.)
  | .sizeofExpr _ x =>
    let t := Index.operandTag "sizeof" l.first l.last
    checkSpan "operand of sizeof" x.loc (· == t)
    expr x
  | .alignofExpr _ x =>
    let t := Index.operandTag "__alignof__" l.first l.last
    checkSpan "operand of __alignof__" x.loc (· == t)
    expr x
  | .compoundLit _ t items braces =>
    typeName t
    initList braces items
  -- (The type name itself, at its span, #530.)
  -- (And against the types of that part, #530 review.)
  | .sizeofType _ t | .alignofType _ _ t =>
    checkSpan (if e matches .sizeofType .. then "type name of sizeof" else "type name of _Alignof") t.loc
      (· == "typeName")
    typeNameIn t ((ix.typesAt t.loc).map View.ofType)
  | .cast _ t x => typeName t; expr x
  | .binary _ _ a b | .assign _ _ a b | .comma _ a b => expr a; expr b
  | .cond _ a b c => expr a; expr b; expr c
  | .vaArg _ x t => expr x; typeName t
  | .offsetof _ t ds =>
    typeName t
    -- (Each designator as written, against the node's, #527.)
    designators ds ((ix.offsetofs[span]?).getD #[])
    for d in ds do designator d
  | .typesCompatible _ a b =>
    -- (Each against its own type of the node.)
    let cs := (ix.compat[span]?).getD #[]
    typeNameIn a (cs.map (View.ofType ·.1))
    typeNameIn b (cs.map (View.ofType ·.2))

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

/-- The types of the tree at the place of the type the specifiers of the
declarator `d` give, from `vs`, those of the type `d` declares (`none`: an
entity with no types at its position); checking, on the way, the typedef
names of the parameters of `d`'s function declarators at their places
(`params`). -/
partial def declViews (d : Syntax.Declarator) (vs : Option (Array View)) : M (Option (Array View)) := do
  let .mk ptrs dd := d
  let mut h ← directViews dd vs
  for p in ptrs.reverse do
    let .mk l qs _ := p
    -- (With its qualifiers, but for those of a whole type of the tree,
    -- which some places drop, `View.outer`: a cast's, a parameter's.)
    h ← derive "pointer declarator" l h fun v => if v.outer || qualsAre v.q qs true then v.ptr else none
  return h

/-- The types at the place inside the types `vs` (`f`) that the derivation
at `l` of a declarator gives (a pointer, an array or a function
declarator), each of which must be of that kind, so that one of `vs`, if
there are any, has it (#524): the declarator is not kept otherwise. (A
type name without its types, which has none, is a gap of its own,
`typeNameIn`; so is a derivation inside one not kept.) -/
partial def derive (kind : String) (l : Loc) (vs : Option (Array View)) (f : View → Option View) :
    M (Option (Array View)) := do
  match vs with
  | none => return none
  | some vs =>
    let r := vs.filterMap f
    if !vs.isEmpty then
      count
      if r.isEmpty then gap kind l
    return some r

partial def directViews (dd : Syntax.DirectDecl) (vs : Option (Array View)) : M (Option (Array View)) := do
  match dd with
  | .name .. | .abstract => return vs
  | .paren _ _ d => declViews d vs
  | .array l inner _ _ size _ =>
    -- (Of the length as written, #530: a variable length array declarator,
    -- its `vlaDeclarator`, a variable one, or an unspecified one where the
    -- type of a type name not evaluated has its bounds erased, as
    -- `sizeof`'s (`ExprNode.sizeofType`), or an incomplete one as a
    -- pointer's target, as a cast's in a static initialiser
    -- (`View.pointee`); `[*]` an unspecified one; an array bound's a fixed
    -- one. Where the type is the declarator's, not a
    -- parameter's, adjusted, nor one composed from several declarations.)
    let ix := (← read).ix
    let want : Option (View → Ast.ArrayLen → Bool) := match size with
      | .star _ => some fun _ len => (len matches .unspecified)
      | .expr _ => some fun v len => if ix.has l.first l.last (· == "vlaDeclarator") then
          (len matches .variable _ | .unspecified) || (v.pointee && len matches .incomplete)
          else (len matches .fixed _)
      | .none => none
    derive "array declarator" l (← directViews inner vs) fun v =>
      match want, v.adjusted || !v.exact || v.named, View.unatomic v.q with
      | some ok, false, .mk (.array _ len) _ _ => if ok v len then View.arr v else none
      | _, _, _ => View.arr v
  | .func l inner ps _ =>
    let w ← directViews inner vs
    -- (The function types, with as many parameters as the list as
    -- written, and variadic if it is: the result's view is what
    -- `View.ret` gives.)
    let ix := (← read).ix
    let arity : Option (Nat × Bool) := match ps with
      | .prototype pds variadic => some (if soleVoid ix pds variadic then 0 else pds.size, variadic)
      | _ => none
    -- (A type composed from several declarations may have none, when an
    -- old-style definition made GCC forget the parameters, #389.)
    let fns ← derive "function declarator" l w fun v => v.fn?.bind fun (f, _) =>
      match arity, f with
      | some (n, va), .mk _ fps fva true => if fps.length == n && fva == va then some v else none
      | some _, .mk _ _ _ false => if v.exact then none else some v
      | none, _ => some v
    if let .prototype pds va := ps then params pds va fns
    return fns.map (·.filterMap View.ret)

/-- The typedef names of the parameters `ps` of a prototype whose function
types are `w`: each against the type of that parameter in them, and the
type of the parameter's own entity, if it has one (a parameter of a
definition); a sole `void` parameter written with a typedef name, `(V)`,
against its `WrittenPart.voidParam` (#518), which every sole `void`
parameter must have (#527). Each declaration but a sole
`void` one must have its `WrittenPart.param` (`paramDecl`). -/
partial def params (ps : Array Syntax.ParamDecl) (variadic : Bool) (w : Option (Array View)) : M Unit := do
  let ix := (← read).ix
  let void := soleVoid ix ps variadic
  -- (A sole `void` parameter, `(void)` or `(V)`, has its `voidParam`,
  -- which tells it from C23's `()`, #527.)
  if void then
    if let some (Syntax.ParamDecl.mk pl _ _ _) := ps[0]? then checkSpan "sole void parameter" pl (· == "voidParam")
  for h : i in [0:ps.size] do
    let .mk pl specs decl pas := ps[i]
    -- (The declaration as written, `WrittenPart.param`: its type before
    -- the adjustment is the type at its place too.)
    let own := (ix.params[Key.mk (Span.ofPair pl.first pl.last)]?).getD #[]
    if !void then paramDecl pl specs decl own
    let vs : Option (Array View) :=
      if ps.size == 1 && ix.has pl.first pl.last (· == "voidParam") then
        some ((ix.typesAt pl).map View.ofType)
      else match w.map (·.filterMap (·.param i)), entityViews ix decl with
        | some a, some b => some (a ++ b)
        | some a, none => some a
        | none, b => b
    let vs := if own.isEmpty then vs else some ((vs.getD #[]) ++ own.map fun p => View.ofType p.type)
    typedefs specs #[decl] #[vs] inDecl #[pas]

/-- A parameter declaration: its `WrittenPart.param`, `own` (those at its
span), must have its identifier (none for an abstract declarator), for a
declarator that ends in a pointer, an array (with or without `static` in
the brackets) or a function, a type of that derivation before the
adjustment, a type after it that the adjustment gives (`adjustedOk`), and
the qualifiers that the function type drops (those of the specifiers, of
the pointer declarator nearest the identifier, in the brackets of the
array declarator nearest it) after it (#524). -/
partial def paramDecl (pl : Loc) (specs : Array Syntax.DeclSpec) (decl : Syntax.Declarator)
    (own : Array ParamPart) : M Unit := do
  let name := declIdent? decl
  let dv := outerDerivation decl
  let qs := match outerQuals decl with
    | some qs => qs
    | none => specs.filterMap fun (s : Syntax.DeclSpec) => match s with | .qual _ q => some q | _ => none
  let has (q : Ast.Quals) : Syntax.TypeQual → Bool
    | .const => q.const | .volatile => q.volatile | .restrict => q.restrict | .atomic => true
  let qualified := qs.any (· != Syntax.TypeQual.atomic)
  -- (`_Atomic` in the brackets of the array declarator nearest the
  -- identifier makes the adjusted pointer atomic.)
  let atomicArray := dv matches some (.array _) && qs.contains .atomic
  count
  -- (The specifiers' qualifiers of a parameter of array or function type
  -- written as a typedef name or `typeof`, `const A a`, are its
  -- elements' or the function type's, `declaredQuals`.)
  let ok := own.any fun p => p.name == name &&
    adjustedOk p.type p.adjusted atomicArray &&
    qs.all (fun q => has p.adjusted.quals q ||
      (dv.isNone && (p.type.ty matches .array .. | .function _) && has (declaredQuals p.type) q)) &&
    match dv with
    | some d => typeDerivation p.type p.isStatic == some d
    | none => !p.isStatic
  if !ok then
    let what := match dv with
      | some (.array true) => " declared as an array with 'static'"
      | some (.array false) => " declared as an array"
      | some .function => " declared as a function"
      | some .pointer => " declared as a pointer"
      | none => ""
    gap ((match name with
      | some n => s!"parameter '{n}'{what}"
      | none => s!"parameter{what}") ++ (if qualified then ", with its qualifiers" else "")) pl

/-- The typedef names of the specifiers `specs` of the declarators `ds`,
each against the types of the tree at its place in the type each
declarator declares (from `vss`, those of the type each declares, `none`
for a declarator with no entity at its position, whose names are checked
against all the tree's typedef names), with those of the parameters of
their function declarators (`declViews`). With an `_Atomic` qualifier
among the specifiers, those of the specifiers are against the type it
makes atomic as written, its `atomicBase` part at the qualifier's span
(which must be there). For a declarator whose `mode` attributes replace
its type, a name may be one of the type they replace (`modeBase`, found by
the attributes of the specifiers, of the declarator, and `extra`, those of
each declarator outside it, before and after it: `T x __attribute__ ((mode
(QI)));`). `kind` names what is not kept. -/
partial def typedefs (specs : Array Syntax.DeclSpec) (ds : Array Syntax.Declarator)
    (vss : Array (Option (Array View))) (kind : String → String)
    (extra : Array (Array Syntax.Attribute) := #[]) : M Unit := do
  let ix := (← read).ix
  let mut bases : Array (Option (Array View)) := #[]
  for h : i in [0:ds.size] do
    bases := bases.push (← declViews ds[i] ((vss[i]?).join))
  -- The qualifiers of the specifiers, at the place of the type they
  -- give inside the type each declarator declares (`const int *p` is not
  -- `int *const p`), not of a whole type, which some places drop
  -- (`View.outer`).
  let quals := specs.filterMap fun (s : Syntax.DeclSpec) => match s with
    | .qual _ q => if q == .atomic then none else some q
    | _ => none
  if !quals.isEmpty then
    for h : i in [0:ds.size] do
      if let some vs := bases[i]?.join then
        if !vs.isEmpty && vs.all (!·.outer) then
          count
          if !vs.any (qualsAre ·.q quals false) then
            let ql := specs.findSome? fun | .qual l _ => some l | _ => none
            gap "qualifiers of the declaration specifiers" ((declName? ds[i]).getD (ql.getD default))
  let names := typedefNamesOfSpecs specs
  if let some l := atomicQual? specs then
    checkSpan "_Atomic" l (· == "atomicBase")
    let base := (ix.typesAt l).map View.ofType
    for (n, nl) in names do
      count
      if !base.any (·.has n) then gap s!"typedef name '{n}' under _Atomic" nl
    return
  let specAttrs := specs.filterMap fun | .attr a => some a | _ => none
  -- (Those of each declarator's type.)
  let modes := ds.mapIdx fun i d => modeNames ix (specAttrs ++ declAttrs d ++ (extra[i]?).getD #[])
  for (n, l) in names do
    count
    let positional := (bases.zip modes).any fun (b, m) => match b with
      | some vs => !vs.any (·.has n) && !m.contains n
      | none => false
    let fallback := bases.any (·.isNone)
    if fallback then
      -- (A declarator with no entity at its position.)
      exclude "typedef name of a declarator with no entity at its position (checked against all the tree's typedef names)"
    if positional || (fallback && !ix.names.contains n) then gap (kind n) l

/-- A type name in an expression or a written part, whose types are `vs`:
its typedef names at their places in them. -/
partial def typeNameIn (tn : Syntax.TypeName) (vs : Array View) : M Unit := do
  let .mk tl specs d := tn
  -- (Its declarator's derivations need its types: none is a gap, the node
  -- or the part that holds them not being there.)
  if vs.isEmpty && (outerDerivation d).isSome then
    count
    gap "type of a type name" tl
  typedefs specs #[d] #[some vs] inTypeName
  specsParts specs
  declarator d

/-- The parts of declaration specifiers that are expressions or type names
(`typeof`, `_Alignas`, `_Atomic (T)`, attributes, structure and
enumeration bodies), and the typedef names in them. -/
partial def specsParts (specs : Array Syntax.DeclSpec) : M Unit := do
  for s in specs do
    match s with
    | .type ts => typeSpec ts
    | .alignasType _ t =>
      -- (Against the type of its `alignofType` node, the `ConstExpr` at
      -- the type name's span, #508, which must be there.)
      let .mk tl _ _ := t
      checkSpan "_Alignas (type name)" tl (· == "alignofType")
      typeNameIn t (((← read).ix.typesAt tl).map View.ofType)
    | .alignasExpr _ x => expr x
    | .attr a => attr a
    | _ => pure ()

partial def typeSpec (ts : Syntax.TypeSpec) : M Unit := do
  match ts with
  | .typeofExpr _ _ _ x =>
    -- (The operand itself, kept as one, #530.)
    checkSpan "operand of typeof" x.loc (· == "typeofOperand")
    expr x
  | .typeofType l _ _ t =>
    checkSpan "typeof (type name)" l (· == "typeofType")
    -- (The type name itself, at its span, #530.)
    checkSpan "type name of typeof" t.loc (· == "typeName")
    typeNameIn t (((← read).ix.typesAt t.loc).map View.ofType)
  | .atomic l t =>
    -- (Against its `atomicBase` part, which has the operand as written.)
    checkSpan "_Atomic (type name)" l (· == "atomicBase")
    typeNameIn t (((← read).ix.typesAt l).map View.ofType)
  | .struct _ (.mk _ attrs _ members trailing _) =>
    for a in attrs do if members.isNone then tagRefAttr a else attr a
    if let some ms := members then
      for m in ms do
        match m with
        | .field l specs ds =>
          -- (Checked against the types of the declaration's members, the
          -- one of each declarator's name, when the tree has them at its
          -- position; otherwise against all the tree's typedef names.)
          let mems := (← read).ix.members[l.pos]?
          let named := ds.filterMap fun (.mk _ d _ as) => d.map (·, as)
          -- (By name, so that a declaration of many members is linear.)
          let byName : Std.HashMap String (Array View) := (mems.getD #[]).foldl (init := {})
            fun m (n, q) => match n with
              | some n => appendAt m n #[View.ofType q]
              | none => m
          let viewsOf (d : Syntax.Declarator) : Option (Array View) := mems.map fun ms =>
            match (declIdent? d).bind (byName[·]?) with
            | some own => own
            | none => ms.map (View.ofType ·.2)
          if named.isEmpty then
            -- (An anonymous structure or union: against the declaration's
            -- members; one that declares nothing, `T;`, against its
            -- `typeName` at the declaration's span, #530.)
            let d : Syntax.Declarator := .mk #[] .abstract
            let here := ((← read).ix.typesAt l).map View.ofType
            let vs := if mems.isNone && ds.isEmpty then some here else viewsOf d
            typedefs specs #[d] #[vs] inDecl
          else
            typedefs specs (named.map (·.1)) (named.map (viewsOf ·.1)) inDecl (named.map (·.2))
          specsParts specs
          for d in ds do
            let .mk _ decl w as := d
            if let some decl := decl then
              declaredName decl ((declIdent? decl).any byName.contains)
              declarator decl
            if let some w := w then expr w
            for a in as do attr a
        | .staticAssert _ c msg => staticAssert c msg
        | .pragma .. => pure ()
    for a in trailing do attr a
  | .enum _ (.mk attrs _ u es trailing _) =>
    for a in attrs do if es.isNone then tagRefAttr a else attr a
    if let some u := u then
      -- (The underlying type, against its `typeName` part.)
      let .mk ul _ _ := u
      typeNameIn u (((← read).ix.typesAt ul).map View.ofType)
    if let some es := es then
      for e in es do
        let .mk _ _ as v := e
        for a in as do attr a
        if let some v := v then expr v
    for a in trailing do attr a
  | .base .. | .typedefName .. => pure ()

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

/-- An attribute that typing ignores, typing the arguments GCC types
(`Syntax.ignoredAttrArgs`, `Elab.keepIgnoredAttrArgs`, #548): those are
checked, the others left out. (Those GCC knows on x86-64 only, which
typing types there, are left out on every target.) -/
partial def ignoredAttr (a : Syntax.Attribute) : M Unit := do
  let .mk _ _ name args _ := a
  let n := normAttr name
  match args with
  | .exprs xs =>
    let typed := (LeanCFrontend.Syntax.ignoredAttrArgs a false).map (·.1)
    for h : i in [0:xs.size] do
      if typed.contains i then within s!"attribute '{n}'" (expr xs[i])
      else exclude s!"argument of an ignored attribute ('{n}', not typed)"
  | .tokens _ => exclude "arguments of a standard attribute kept as tokens"
  | .none => pure ()

/-- An attribute before the tag of a structure, union or enumeration
specifier without a body: a GNU one (and `[[gnu::assume]]`) is ignored
(`Elab.ignoredOfTagReference`, #548), another one is as elsewhere. -/
partial def tagRefAttr (a : Syntax.Attribute) : M Unit := do
  let .mk _ ns name _ std := a
  if !std || (normAttr name == "assume" && (ns == some "gnu" || ns == some "__gnu__")) then ignoredAttr a
  else attr a

/-- An attribute of a statement or a label: GNU `assume`'s arguments,
which typing types and keeps (`Elab.assumeArgs`, #520), and those of the
other GNU attributes that GCC types there, and ignores (`ignoredAttr`;
`fallthrough`'s, #544, #548). -/
partial def stmtAttr (a : Syntax.Attribute) : M Unit := do
  let .mk _ _ _ args _ := a
  match args with
  | .exprs xs =>
    if isGnuAssume a then within "attribute 'assume'" do
      for x in xs do expr x
    else ignoredAttr a
  | .tokens _ => exclude "arguments of a standard attribute kept as tokens"
  | .none => pure ()

partial def declarator (d : Syntax.Declarator) : M Unit := do
  let .mk ptrs dd := d
  for p in ptrs do
    let .mk _ _ as := p
    for a in as do attr a (pointer := true)
  directDecl dd

/-- The expressions and attributes of a declarator (its typedef names are
`typedefs`'). -/
partial def directDecl (dd : Syntax.DirectDecl) : M Unit := do
  match dd with
  | .name _ _ as => for a in as do attr a
  | .abstract => pure ()
  | .paren l as d =>
    -- (Which only group the declarator, `WrittenPart.parens`, #524.)
    checkSpan "declarator parentheses" l (· == "paren")
    for a in as do attr a
    declarator d
  | .array l inner _ _ size as =>
    directDecl inner
    -- (A variable length array declarator, with its span: one whose size
    -- is not that of an array of fixed length, a `ConstExpr`, #530.)
    match size with
    | .expr x =>
      expr x
      count
      let ix := (← read).ix
      let vla := ix.has l.first l.last (· == "vlaDeclarator")
      let fixed := ix.has x.loc.first x.loc.last (· == "arrayBound")
      if !vla && !fixed then gap "variable length array declarator" l
      else if vla && fixed then gap "array declarator of fixed length" l
    | .star sl =>
      checkSpan "[*]" sl (· == "star")
      checkSpan "variable length array declarator" l (· == "vlaDeclarator")
    | .none => pure ()
    for a in as do attr a
  | .func _ inner ps as =>
    directDecl inner
    match ps with
    | .prototype params _ =>
      for p in params do
        let .mk _ specs decl pas := p
        specsParts specs
        declarator decl
        for a in pas do attr a
    | .identList _ => pure ()
    | .empty pas =>
      for a in pas do ignoredAttr a
      -- (No `voidParam` inside `()`: C23's `()` is not `(void)`, #527.)
      count
      let r ← read
      if let some sl := dd.suffix? r.toks then
        -- (After the attributes there, whose arguments may hold parameter
        -- lists of their own, `sizeof (int (*)(void))`, Codex review of
        -- #548.)
        let first := pas.foldl (fun m (.mk l _ _ _ _) => max m (l.last + 1)) sl.first
        if (List.range (sl.last + 1 - first)).any fun k => r.ix.voidParams.contains (first + k) then
          gap "parameter list () (no void parameter)" sl
    for a in as do attr a

/-- The expressions of a designator. -/
partial def designator (d : Syntax.Designator) : M Unit := do
  match d with
  | .field .. => pure ()
  | .index _ x => expr x
  | .range _ a b => expr a; expr b

/-- The designators `ds` as written against those of one candidate of
`cands` (the tree's, of the nodes with the construct's span), the one
that has the most of them, with as many designators (#527): each must be
its designator at its place, with its span, its kind (a member's with its
name) and the spans of its expressions. -/
partial def designators (ds : Array Syntax.Designator) (cands : Array (Array DesigKey)) : M Unit := do
  let want := ds.map DesigKey.ofSyntax
  let score (c : Array DesigKey) : Nat :=
    if c.size != want.size then 0 else (want.zipIdx.filter fun (k, j) => c[j]? == some k).size
  let best := cands.foldl (init := (none : Option (Array DesigKey))) fun b c =>
    if c.size != want.size then b else match b with
      | some b' => if score c > score b' then some c else b
      | none => some c
  for h : j in [0:ds.size] do
    count
    if !(best.any (·[j]? == some want[j]!)) then gap (designatorKind ds[j]) ds[j].loc

/-- A braced list: its span, and its items against one list of the tree
with its span (`Index.lists`), the one that keeps the most of them, with
as many items (none too: empty braces are a list of no items): each
item's designators (`designators`) and its initialiser at its span (an
expression's, or inside the parentheses around it, for a compound literal
or a string that the tree keeps as a list or a string; a list's braces),
#527. -/
partial def initList (l : Loc) (items : Array Syntax.InitItem) : M Unit := do
  checkSpan "braced initialiser" l (· == "initList")
  let ix := (← read).ix
  let lists := ((ix.lists[Key.mk (Span.ofPair l.first l.last)]?).getD #[]).filter (·.size == items.size)
  let want : Array (Array DesigKey × Array Span) := items.map fun (.mk ds init) =>
    (ds.map DesigKey.ofSyntax, match init with
      | .expr x => parenSpans x
      | .list bl _ => #[Span.ofPair bl.first bl.last])
  -- (Each item's span and its designator list's, #530.)
  let own : Array (Span × Option Span) := items.map fun it@(.mk ds _) =>
    (Span.ofPair it.loc.first it.loc.last, match ds[0]?, ds.back? with
      | some a, some b => some (Span.ofPair a.loc.first b.loc.last)
      | _, _ => none)
  let itemOk (k : ItemKey) (w : Array DesigKey × Array Span) (o : Span × Option Span) : Nat :=
    (if k.designators == w.1 then 1 else 0) + (if k.init.any w.2.contains then 1 else 0) +
      (if k.span == o.1 then 1 else 0) + (if k.designatorList == o.2 then 1 else 0)
  let score (c : Array ItemKey) : Nat :=
    ((c.zip want).zip own).foldl (fun n ((k, w), o) => n + itemOk k w o) 0
  let best := lists.foldl (init := (none : Option (Array ItemKey))) fun b c => match b with
    | some b' => if score c > score b' then some c else b
    | none => some c
  count
  if best.isNone then gap "items of a braced initialiser" l
  for h : i in [0:items.size] do
    let .mk ds init := items[i]
    if let some c := best then
      let k := c[i]!
      let il := match init with
        | .expr x => x.loc
        | .list bl _ => bl
      let mut found := false
      for h : j in [0:ds.size] do
        count
        if k.designators.size != ds.size || k.designators[j]? != some (DesigKey.ofSyntax ds[j]) then
          gap (designatorKind ds[j]) ds[j].loc
          found := true
      -- (Designators the item does not have: `{ 1 }` is not `{ .a = 1 }`.)
      if !found && k.designators != (want[i]!).1 then
        count
        gap "designators of an item" il
      count
      if !k.init.any (want[i]!).2.contains then gap "initialiser of an item" il
      -- (The item itself, and its designator list, with their spans, #530.)
      let (isp, dl) := own[i]!
      count
      if k.span != isp then gap "initialiser item" items[i].loc
      if ds.size > 0 || k.designatorList.isSome then
        count
        if k.designatorList != dl then
          gap "designator list" ((ds[0]?.map fun d => d.loc.upTo ((ds.back?.getD d).loc)).getD il)
    for d in ds do designator d
    initializer init

partial def initializer (i : Syntax.Initializer) : M Unit := do
  match i with
  | .expr x => expr x
  | .list l items => initList l items

partial def staticAssert (c : Syntax.Expr) (msg : Option (Loc × Syntax.StrLit)) : M Unit := do
  expr c
  if let some (ml, _) := msg then checkSpan "_Static_assert message" ml (· == textTag "_Static_assert" 1)

/-- A declaration, its typedef names against the types of the entities
its declarators declare (`vss`: by default, those at each one's
identifier). -/
partial def declaration (d : Syntax.Declaration) (vss : Option (Array (Option (Array View))) := none)
    (found : Option (Array Bool) := none) : M Unit := do
  match d with
  | .mk dl specs inits =>
    -- (A declaration that declares nothing, `F;` or `int;`, has no
    -- entity whose type would keep its typedef names: GCC warns.)
    if inits.isEmpty then
      -- (But for the type an `_Atomic` qualifier makes atomic, which its
      -- `atomicBase` keeps.)
      if (atomicQual? specs).isSome then typedefs specs #[] #[] inDecl
      else if !(typedefNamesOfSpecs specs).isEmpty then
        -- (Against the type its specifiers give, its `typeName` part at the
        -- declaration's span, #530.)
        typedefs specs #[.mk #[] .abstract] #[some (((← read).ix.typesAt dl).map View.ofType)] inDecl
      specsParts specs
    else
      let ix := (← read).ix
      let ds := inits.map fun (.mk _ _ d _ _ _) => d
      let vss := vss.getD (ds.map (entityViews ix))
      for h : i in [0:ds.size] do declaredName ds[i] (found.bind (·[i]?))
      typedefs specs ds vss inDecl
        (inits.map fun (.mk _ lead _ _ as _) => lead ++ as)
      specsParts specs
    for i in inits do
      let .mk _ lead decl lbl as init := i
      for a in lead do attr a
      declarator decl
      -- (The assembler name, `WrittenPart.text`, #524.)
      if let some (ml, _) := lbl then checkSpan "asm label" ml (· == textTag "asm" 0)
      for a in as do attr a
      if let some init := init then initializer init
  | .staticAssert _ c msg => staticAssert c msg

/-- A statement: its kind, by the span of its expression (`stmtKind`),
and what is in it. -/
partial def stmt (s : Syntax.Stmt) : M Unit := do
  match s with
  | .labeled _ _ as s => for a in as do stmtAttr a
                         noSpan "labelled statement"
                         stmt s
  | .attributed _ as s => for a in as do stmtAttr a
                          stmt s
  | .case _ e s => expr e; noSpan "case label"; stmt s
  | .caseRange _ a b s => expr a; expr b; noSpan "case label"; stmt s
  | .default _ s => noSpan "default label"; stmt s
  | .withPragma l text s => pragmaStmt l text; stmt s
  | .compound _ items =>
    noSpan "compound statement"
    for it in items do
      match it with
      | .decl d => declaration d
      | .stmt s => stmt s
  | .expr _ as e =>
    for a in as do stmtAttr a
    match e with
    | some e =>
      expr e
      stmtKind "expression statement" e "exprStmt"
    | none => noSpan "null statement"
  | .if _ c t e =>
    expr c
    -- (With its `else` if one is written, `else ;` too, #527.)
    let want := if e.isSome then "if-else" else "if"
    checkSpan (if e.isSome then "if statement with else" else "if statement without else") c.loc (· == want)
    nullBranch "then" c.loc t "then branch of an if statement"
    if let some e := e then nullBranch "else" c.loc e "else branch of an if statement"
    stmt t
    if let some e := e then stmt e
  | .switch _ e b =>
    expr e; stmtKind "switch statement" e "switch"; nullBranch "body" e.loc b "body of a switch statement"; stmt b
  | .while _ e b =>
    expr e; stmtKind "while statement" e "while"; nullBranch "body" e.loc b "body of a while statement"; stmt b
  | .doWhile _ b c =>
    stmt b; expr c; stmtKind "do statement" c "do"; nullBranch "body" c.loc b "body of a do statement"
  | .for _ i c st b =>
    match i with
    | .expr x =>
      expr x
      -- (Kept as an expression statement before the loop, in its block.)
      stmtKind "expression of a for statement's first clause" x "exprStmt"
    | .decl d => declaration d
    | .none => pure ()
    if let some c := c then expr c
    if let some x := st then expr x
    -- (With the kind of its first clause, whether it has a condition, and
    -- its step's span, by the first of its condition and step.)
    let want := forTag (match i with | .none => "none" | .expr _ => "expr" | .decl _ => "decl") c.isSome
      (st.map fun x => Span.ofPair x.loc.first x.loc.last)
    match c, st with
    | some x, _ | none, some x =>
      stmtKind "for statement" x want
      nullBranch "body" x.loc b "body of a for statement"
    | none, none => noSpan "for statement without a condition or a step"
    stmt b
  | .computedGoto _ x => expr x; stmtKind "computed goto" x "computedGoto"
  | .return _ e =>
    match e with
    | some e => expr e; stmtKind "return statement" e "return"
    | none => noSpan "return statement without an expression"
  | .asm (.mk l _ _ extended outs ins _ _) =>
    -- (By its position, with its operand counts, #527.)
    count
    if !(((← read).ix.asms[l.pos]?).getD #[]).contains (outs.size, ins.size, !extended) then gap "asm statement" l
    for o in outs ++ ins do
      let .mk _ _ _ x := o
      expr x
  | .goto .. => noSpan "goto statement"
  | .continue _ => noSpan "continue statement"
  | .break _ => noSpan "break statement"
  | .pragma l text => pragmaStmt l text

/-- A `#pragma` statement: one of the tree with its position and text
(#527). -/
partial def pragmaStmt (l : Loc) (text : String) : M Unit := do
  count
  if !(((← read).ix.pragmas[l.pos]?).getD #[]).contains text then gap "pragma" l

/-- The branch or body `s` (`what`) of the statement found at `key`: a
null statement if and only if the tree's is (`Index.nullTag`, #527). -/
partial def nullBranch (what : String) (key : Loc) (s : Syntax.Stmt) (kind : String) : M Unit := do
  count
  let tree := (← read).ix.has key.first key.last (· == s!"null {what}")
  if isNull s != tree then gap kind s.loc
where
  isNull : Syntax.Stmt → Bool
    | .expr _ _ none => true
    | .attributed _ _ s => isNull s
    | _ => false

/-- A statement of the kind `want` (`Index.addStmt`), found by the span of
its expression `e` (#527). -/
partial def stmtKind (kind : String) (e : Syntax.Expr) (want : String) : M Unit :=
  checkSpan kind e.loc (· == want)

/-- A statement that has no expression to find it by: the tree's
statements have no spans (counted, as left out). -/
partial def noSpan (kind : String) : M Unit :=
  exclude s!"{kind} (no expression; the tree's statements have no spans)"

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
          declaredName f.decl
          typedefs f.specs #[f.decl] #[entityViews ix f.decl] inDecl
          specsParts f.specs
          declarator f.decl
          -- (A K&R parameter's declaration: against the type of the
          -- parameter, which is at its identifier in the list.)
          let krNames := identListOf f.decl
          for k in f.krDecls do
            match k with
            | .mk _ _ inits =>
              -- (Its identifier is the parameter's in the list, by name.)
              let inList (d : Syntax.Declarator) : Option Loc :=
                (declIdent? d).bind fun n => (krNames.find? (·.2 == n)).map (·.1)
              declaration k (some (inits.map fun (.mk _ _ d _ _ _) => (inList d).bind fun l => ix.atPos[l.pos]?))
                (some (inits.map fun (.mk _ _ d _ _ _) => (inList d).any fun l =>
                  ((ix.declNames[l.pos]?).getD #[]).contains ((declIdent? d).getD "")))
            | .staticAssert .. => declaration k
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
