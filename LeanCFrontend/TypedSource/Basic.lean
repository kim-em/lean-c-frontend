/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Ast.Program
import LeanCFrontend.Target

/-!
# The typed source tree

The output of typing, the first stage of the elaborator (PLAN.md,
*Staged elaboration*), and the input of lowering (`TypedSource.lower`),
which produces the elaborated AST from it. Every expression has its type
and value category, every implicit conversion is explicit, scopes,
typedef names (`QualType.written`), tags and linkage are resolved and
constant expressions are evaluated, as in the AST; unlike the AST, the tree
keeps the parentheses as written (`ExprNode.paren`) and each expression's
span (`Span`), and every diagnostic about the program has been reported.

The node types mirror the AST's (`Ast.ExprNode`, `Ast.InitStep`,
`Ast.Stmt`): a constructor of the same name means what the AST's does, and
the constructors the AST lacks are source constructs that lowering
rewrites. `docs/AST.md`, *The typed source tree*, documents the tree and
its JSON encoding (`--emit=typed-json`).
-/

namespace LeanCFrontend.TypedSource

open LeanCFrontend.Ast (QualType FunType ValueCat VarRef ConvKind UnaryArith ArithKind ArithOp
  CmpKind CmpOp CompositeId Builtin MemOrder AtomicRMWOp SubobjectStep AsmInfo Pragma ForInit
  FloatBits LocalVar)

/-- The source span of a construct: its first and last tokens, as indices
into the translation unit's token sequence (`Syntax.Loc.first` and
`Syntax.Loc.last`). -/
structure Span where
  /-- `first * 2 ^ 32 + last` (`Span.first`, `Span.last`), one number, so
  that a span takes no allocation of its own: the token indices of a
  translation unit are below `2 ^ 32` (the JSON decoder refuses others). -/
  packed : Nat := 0
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- The span from the token `first` to the token `last` (both below
`2 ^ 32`). -/
def Span.ofPair (first last : Nat) : Span := ⟨first * 2 ^ 32 + last % 2 ^ 32⟩

/-- The index of the construct's first token. -/
def Span.first (s : Span) : Nat := s.packed / 2 ^ 32

/-- The index of the construct's last token. -/
def Span.last (s : Span) : Nat := s.packed % 2 ^ 32

mutual

/-- A typed expression: its node, type, value category and position (as
`Ast.Expr`), and the span of the source construct it was elaborated from
(`Span`; the default for a node the elaborator adds, such as an implicit
conversion, takes its operand's). -/
inductive Expr where
  | mk (node : ExprNode) (ty : QualType) (cat : ValueCat) (loc : SrcPos) (span : Span)
  deriving Repr, BEq

/-- The nodes of `Ast.ExprNode`, with the same meaning, and the source
constructs that lowering removes. -/
inductive ExprNode where
  /-- Parentheses as written, `( e )`, and `inner` more pairs directly
  inside them, `((( e )))` with `inner = 2`: the node has the type,
  category and position of `e`, and its own span, `[a, b]`, is that of the
  outermost pair; the pair `i` pairs inside it has the span `[a + i, b - i]`
  (each `(` and `)` is one token). One node for a run of parentheses, so
  that a reader that looks through them (`Expr.node`) takes one step and
  the run costs no more than one pair (`Expr.paren`). Lowering drops it. -/
  | paren (e : Expr) (inner : Nat)
  | sizeofExpr (operand value : Expr)
  /-- A generic selection (C11 6.5.1.1) as written: the controlling
  expression (typed, without lvalue conversion, not evaluated), the
  selected association's expression `selected`, whose type, category and
  position the node has, the type of each association in order (`none`
  for `default`), the expressions of the others, in order, and the index
  `index` of the selected one among all. The others are typed and
  checked, but not evaluated: the objects, temporaries and string
  literals they would make are not part of the program. Lowering, and
  `Expr.node`, see `selected`. -/
  | generic (control selected : Expr) (types : Array (Option QualType)) (others : Array Expr) (index : Nat)
  /-- A call of the builtin `name` that the AST has as another node (a
  constant, a conversion, a call of a library function, an atomic
  operation), as written: its arguments, typed (those of
  `__builtin_constant_p` typed and checked but not evaluated, as a generic
  selection's other associations; none for an atomic builtin, whose
  arguments are in `value`), and `value`, the expression it lowers to,
  whose type, category and position the node has. Lowering, and
  `Expr.node`, see `value`. -/
  | builtinCall (name : String) (args : Array Expr) (value : Expr)
  /-- A compound assignment (`op` is `"+="` and the like) or an increment
  or decrement (`"++x"`, `"--x"`, `"x++"`, `"x--"`) of an atomic object,
  as written (C11 6.5.16.2p3, 6.5.2.4p2): the object `lhs` and the operand
  `rhs` (an rvalue; `none` for `++` and `--`), and `value`, the atomic
  read-modify-write typing made of it, whose type, category and position
  the node has. Lowering, and `Expr.node`, see `value`. -/
  | atomicCompound (op : String) (lhs : Expr) (rhs : Option Expr) (value : Expr)
  | vlaSizeofExpr (operand size : Expr) (evaluate : Bool)
  | var (v : VarRef)
  | intConst (value : Int)
  | floatConst (v : FloatBits)
  | complexConst (re im : FloatBits)
  | stringLit (symbol : String)
  | sizeofType (operand : QualType) (value : Nat)
  | alignofType (operand : QualType) (value : Nat)
  | vlaSizeof (operand : QualType) (size : Expr)
  | vlaBoundExpr (bound : String) (size rest : Expr)
  /-- An expression `e` of a type name of variably modified type (a cast,
  `sizeof`, `va_arg` or compound literal operand, C11 6.7.7), after its
  declarator's bounds as written (`bounds`, in order): the statements
  `vlaBound` setting each hidden bound from its size, and the evaluations
  of `typeof` operands, `(void) y` as `expr` statements (C11 6.5p2,
  6.7.6.2p5). It has `e`'s type and is an rvalue. Lowering makes each
  bound a `vlaBoundExpr` and each evaluation `(({ (void) y; })), rest`
  around `e` (`docs/AST.md`, *Variably modified types*). -/
  | vmTypeName (bounds : Array Stmt) (e : Expr)
  | conv (kind : ConvKind) (e : Expr) (fromCast : Bool) (fenvAccess : Bool)
  | unary (op : UnaryArith) (kind : ArithKind) (e : Expr)
  | logNot (e : Expr)
  | arith (op : ArithOp) (kind : ArithKind) (lhs rhs : Expr) (fenvAccess : Bool)
  | cmp (op : CmpOp) (kind : CmpKind) (lhs rhs : Expr) (fenvAccess : Bool)
  | ptrAdd (ptr idx : Expr) (elemSize : Nat) (subtract : Bool)
  | ptrDiff (lhs rhs : Expr) (elemSize : Nat)
  | vmPtrAdd (ptr idx : Expr) (elemSize : Expr) (subtract : Bool)
  | vmPtrDiff (lhs rhs : Expr) (elemSize : Expr)
  | logAnd (lhs rhs : Expr)
  | logOr (lhs rhs : Expr)
  | cond (c t e : Expr)
  | comma (lhs rhs : Expr)
  | deref (e : Expr) (subscript : Bool)
  | addrOf (e : Expr)
  | member (e : Expr) (composite : CompositeId) (index : Nat)
  | bitField (e : Expr) (composite : CompositeId) (index : Nat)
  | complexPart (imag : Bool) (e : Expr)
  | assign (lhs rhs : Expr)
  | compoundAssign (op : ArithOp) (kind : ArithKind) (lhs rhs : Expr)
    (computeType : QualType) (toCompute fromCompute : ConvKind) (fenvAccess : Bool)
  | ptrCompoundAssign (lhs idx : Expr) (elemSize : Nat) (subtract : Bool)
  | intPtrAddAssign (lhs ptr : Expr) (elemSize : Nat) (fromCompute : ConvKind)
  | incDec (pre inc : Bool) (lhs : Expr) (kind : ArithKind) (computeType : QualType)
    (fenvAccess : Bool)
  | ptrIncDec (pre inc : Bool) (lhs : Expr) (elemSize : Nat)
  | vmPtrCompoundAssign (lhs idx : Expr) (elemSize : Expr) (subtract : Bool)
  | vmPtrIncDec (pre inc : Bool) (lhs : Expr) (elemSize : Expr)
  | call (fn : Expr) (args : Array Expr) (fnType : FunType)
  | builtin (b : Builtin) (args : Array Expr) (name : String) (fenvAccess : Bool)
  | vaArg (ap : Expr)
  /-- A compound literal (C11 6.5.2.5), the automatic object `name` with
  its initialiser as written (`Init`); lowering gives its steps. -/
  | compoundLit (name : String) (init : Init)
  | stmtExpr (locals : Array String) (body : Array Stmt) (value : Option Expr)
  | atomicLoad (obj : Expr) (order : MemOrder) (buffer : Bool)
  | atomicStore (obj val : Expr) (order : MemOrder) (buffer : Bool)
  | atomicExchange (obj val : Expr) (order : MemOrder) (buffer : Bool)
  | atomicRMW (op : AtomicRMWOp) (obj val : Expr) (fetchOld : Bool) (order : MemOrder)
  | atomicCompareExchange (obj expected desired : Expr) (weak : Bool) (success failure : MemOrder)
      (buffer writeBack : Bool)
  | atomicFence (order : MemOrder)
  | atomicSignalFence (order : MemOrder)
  deriving Repr, BEq
/-- The initialiser of an automatic object as written (C11 6.7.9), its
designators and brace elision resolved, as for a static one
(`StaticInit`): the tree follows the object's type. Each explicit
initialiser has its position in the initialiser list (`key`, increasing in
list order), from which lowering orders the steps (`docs/AST.md`,
*Initialisers*). -/
inductive Init where
  /-- Not explicitly initialised: zero. -/
  | none
  /-- Empty braces (C23 6.7.10p11): zero, at their place in the list. -/
  | empty (key : Nat)
  /-- A scalar, or a whole structure or union: the value, converted to the
  subobject's unqualified type. -/
  | expr (e : Expr) (key : Nat)
  /-- The value of a GNU range designator that has side effects
  (`[lo ... hi] = e`), evaluated once (GCC manual, *Designated Inits*) into
  the temporary `temp`, an automatic object typing made, which every
  element of the range then reads. -/
  | rangeValue (temp : String) (e : Expr) (key : Nat)
  /-- A character array initialised from a string literal's code units
  (with the terminating null character, which may not fit). -/
  | string (units : Array Nat) (key : Nat)
  /-- An array: the initialised elements, as disjoint inclusive ranges in
  increasing order (a GNU range gives one entry for its elements). -/
  | array (entries : Array InitEntry)
  /-- A structure: one initialiser per member, in member order. -/
  | struct (members : Array Init)
  /-- A union: the member initialised, by index, and its initialiser. -/
  | union (index : Nat) (init : Init)
  deriving Repr, BEq

/-- The elements `lo` to `hi` of an array, each with the initialiser
`init` (`Init.array`). -/
inductive InitEntry where
  | mk (lo hi : Nat) (init : Init)
  deriving Repr, BEq

/-- As `Ast.InitStep`. -/
inductive InitStep where
  | store (path : Array SubobjectStep) (value : Expr)
  | zero (path : Array SubobjectStep)
  | string (path : Array SubobjectStep) (units : Array Nat) (count : Nat)
  deriving Repr, BEq

/-- As `Ast.Stmt`. -/
inductive Stmt where
  | expr (e : Expr)
  | init (name : String) (steps : Array InitStep)
  /-- The declaration of the automatic object `name` of type `type` with
  the initialiser `init` as written: lowering gives the `init` statement
  with its steps. When a value after the first step names the object
  (`int a[2] = { [1] = 1, [0] = a[1] }`), each such value is evaluated
  first, before every store, into a temporary of `temps` (in step order:
  automatic objects typing made, `__initv`), by an `init` statement of
  its own before the object's (`docs/AST.md`, *Initialisers*). -/
  | initObject (name : String) (type : QualType) (init : Init) (temps : Array String)
  | block (locals : Array String) (body : Array Stmt)
  | ite (c : Expr) (t e : Stmt)
  | while (c : Expr) (body : Stmt)
  | doWhile (body : Stmt) (c : Expr)
  | «for» (cond : Option Expr) (step : Option Expr) (body : Stmt) (init : ForInit)
  | switch (e : Expr) (body : Stmt)
  | case (lo hi : Int) (s : Stmt)
  | default (s : Stmt)
  | label (name : String) (s : Stmt)
  | goto (name : String)
  | «break»
  | «continue»
  | ret (e : Option Expr)
  | null
  | vlaBound (bound : String) (size : Expr)
  /-- The evaluation of the operand of `typeof` of variably modified type
  (C23 6.7.2.5p2), among the bounds of the declaration or type name it is
  in: the operand as written (typed, without lvalue conversion or decay),
  and `value`, `(void) operand`, the expression lowering evaluates. -/
  | typeofOperand (operand value : Expr)
  | vlaAlloc (name : String) (size : Expr) (align : Nat)
  /-- The declaration of the variable length array object `name` of type
  `type` (C11 6.7.6.2p4), allocated with the alignment `align` when it is
  reached, at the position `loc`: lowering gives the `vlaAlloc` of its size,
  computed from the type's hidden bounds and lengths (`docs/AST.md`,
  *Variably modified types*), its innermost element that is not a variable
  length array having the size `elemSize`. -/
  | vlaObject (name : String) (type : QualType) (elemSize align : Nat) (loc : SrcPos)
  | vlaFree (names : Array String)
  | vlaExit (names : Array String) (jump : Stmt)
  | vmDecl (name : String)
  | vmStatic (symbol : String) (type : QualType)
  /-- A typedef declaration at block scope, of the name `name` for the type
  `type` (C11 6.7.8): after the statements setting its bounds, if it is
  variably modified (6.7.8p3). Lowering removes it. -/
  | typedef (name : String) (type : QualType)
  | asm (info : AsmInfo) (outputs inputs : Array Expr)
  | pragma (directive : Pragma)
  deriving Repr, BEq

end

instance : Inhabited ExprNode := ⟨.intConst 0⟩
instance : Inhabited Expr := ⟨.mk default default .rvalue default {}⟩
instance : Inhabited Stmt := ⟨.null⟩
instance : Inhabited InitStep := ⟨.zero #[]⟩
instance : Inhabited Init := ⟨.none⟩

/-- Whether an initialiser is `none` (not explicitly initialised). -/
def Init.isNone : Init → Bool
  | .none => true
  | _ => false

/-- Whether a statement is a `vlaBound` (which lowering makes a
`vlaBoundExpr` in a `vmTypeName`; any other, a comma operator). -/
def Stmt.isVlaBound : Stmt → Bool
  | .vlaBound .. => true
  | _ => false

def InitEntry.lo : InitEntry → Nat | .mk lo _ _ => lo
def InitEntry.hi : InitEntry → Nat | .mk _ hi _ => hi
def InitEntry.init : InitEntry → Init | .mk _ _ i => i

namespace Expr

/-- The node, as written: a `paren` node is its own. -/
def rawNode : Expr → ExprNode | .mk n _ _ _ _ => n
def ty : Expr → QualType | .mk _ t _ _ _ => t
def cat : Expr → ValueCat | .mk _ _ c _ _ => c
def loc : Expr → SrcPos | .mk _ _ _ l _ => l
def span : Expr → Span | .mk _ _ _ _ s => s

/-- The expression inside any parentheses, the value of a `sizeof`
expression, the selected association of a generic selection and the value
of a builtin call or atomic compound assignment: what the elaborator sees
(`node`). -/
def unparen : Expr → Expr
  | .mk (.paren x _) _ _ _ _ => x.unparen
  | .mk (.sizeofExpr _ v) _ _ _ _ => v.unparen
  | .mk (.generic _ x _ _ _) _ _ _ _ => x.unparen
  | .mk (.builtinCall _ _ v) _ _ _ _ => v.unparen
  | .mk (.atomicCompound _ _ _ v) _ _ _ _ => v.unparen
  | e => e

/-- The node inside any parentheses: what the expression is, for the
elaborator, which looks through `paren` nodes (`(e)` is `e` as a value, an
lvalue, a function designator and a null pointer constant). -/
@[inline] def node (e : Expr) : ExprNode :=
  match e.rawNode with
  | .paren .. | .sizeofExpr .. | .generic .. | .builtinCall .. | .atomicCompound .. => e.unparen.rawNode
  | n => n

/-- `e` with the span `s`. -/
def withSpan (s : Span) : Expr → Expr
  | .mk n t c l _ => .mk n t c l s

/-- `( e )`, with the span `s` of the parentheses: when `e` is itself a
`paren` node directly inside them, its node, with one more pair. -/
def paren (e : Expr) (s : Span) : Expr :=
  match e with
  | .mk (.paren x inner) t c l s0 =>
    if s0.first == s.first + 1 && s0.last + 1 == s.last then .mk (.paren x (inner + 1)) t c l s
    else .mk (.paren e 0) e.ty e.cat e.loc s
  | _ => .mk (.paren e 0) e.ty e.cat e.loc s

/-- The pairs inside the outermost of a `paren` node of span `s`, as
nested `paren` nodes, one pair each, around `e`: what the JSON encoding
writes. -/
def nestParens (e : Expr) (s : Span) (inner : Nat) : Expr :=
  (List.range inner).foldr (fun i x => .mk (.paren x 0) x.ty x.cat x.loc
    (Span.ofPair (s.first + i + 1) (s.last - (i + 1)))) e

end Expr

/-- The initialiser of an object with static storage, typed as written
(`Program.globalInits`): its structure is the initialiser with designators
and brace elision resolved, and each scalar is the typed expression
(converted to the subobject's type) whose value typing evaluates into the
object's `Ast.GlobalInit`. -/
inductive StaticInit where
  /-- Not explicitly initialised, or by empty braces. -/
  | zero
  /-- A scalar, or a whole structure or union, as written. -/
  | scalar (e : Expr)
  /-- A character array initialised from a string literal's code units. -/
  | string (units : Array Nat)
  /-- An array: the initialised elements, as disjoint inclusive ranges
  `(lo, hi, init)` in increasing order. -/
  | array (entries : Array (Nat × Nat × StaticInit))
  /-- A structure: one initialiser per member, in member order. -/
  | struct (members : Array StaticInit)
  /-- A union: the member initialised, by index, and its initialiser. -/
  | union (index : Nat) (init : StaticInit)
  deriving Repr, Inhabited, BEq

/-- As `Ast.FunctionBody`, with a typed body. -/
structure FunctionBody where
  params : Array Ast.Param
  locals : Array LocalVar
  knr : Bool := false
  body : Stmt
  deriving Repr, Inhabited, BEq

/-- As `Ast.FunctionDecl`, with a typed body. -/
structure FunctionDecl where
  name : String
  symbol : String
  type : FunType
  linkage : Ast.Linkage
  definition : Ast.FunctionDef
  isInline : Bool
  noreturn : Bool
  alwaysInline : Bool := false
  noinline : Bool := false
  attrs : Ast.SymbolAttrs := {}
  body : Option FunctionBody := none
  align : Option Nat := none
  loc : SrcPos
  outputLoc : Option SrcPos := none
  declLocs : Array Ast.DeclLoc := #[]
  ownAttrs : Option Ast.SymbolAttrs := none
  deriving Repr, Inhabited, BEq

/-- A typed translation unit: what `Ast.Program` has, with typed function
bodies, and the target itself rather than its name, for the layout facts
lowering and its readers need (sizes, alignments, lock-free sizes).
Objects with static storage keep their evaluated initialisers
(`Ast.GlobalInit`): typing evaluates constant expressions. -/
structure Program where
  target : Target
  composites : Array Ast.Composite
  enums : Array Ast.EnumInfo
  globals : Array Ast.GlobalVar
  functions : Array FunctionDecl
  strings : Array Ast.StringData
  typedefs : Array (String × QualType) := #[]
  fileAsms : Array Ast.FileAsm := #[]
  builtins : Array Ast.BuiltinDecl := #[]
  pragmas : Array Pragma := #[]
  sharedGlobals : Array Ast.GlobalVar := #[]
  sharedFunctions : Array FunctionDecl := #[]
  /-- The typed initialiser of each object of `globals`, in order (`none`
  for an object without one). -/
  globalInits : Array (Option StaticInit) := #[]
  /-- The typed initialiser of each object of `sharedGlobals`, in order. -/
  sharedGlobalInits : Array (Option StaticInit) := #[]
  /-- Whether some atomic structure or union type was formed while its
  base was incomplete: its layout is recorded as size and alignment 0, and
  lowering gives every such type its final layout (`Link.fixAtomics`). -/
  earlyAtomics : Bool := false
  deriving Inhabited

end LeanCFrontend.TypedSource
