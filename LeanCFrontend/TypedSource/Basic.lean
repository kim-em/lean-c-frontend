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
  first : Nat := 0
  last : Nat := 0
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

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
  /-- Parentheses as written, `( e )`: the node has the type, category and
  position of `e`, and lowering drops it. -/
  | paren (e : Expr)
  | sizeofExpr (operand value : Expr)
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
  | compoundLit (name : String) (init : Array InitStep)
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
  | vlaAlloc (name : String) (size : Expr) (align : Nat)
  | vlaFree (names : Array String)
  | vlaExit (names : Array String) (jump : Stmt)
  | vmDecl (name : String)
  | vmStatic (symbol : String) (type : QualType)
  | asm (info : AsmInfo) (outputs inputs : Array Expr)
  | pragma (directive : Pragma)
  deriving Repr, BEq

end

instance : Inhabited ExprNode := ⟨.intConst 0⟩
instance : Inhabited Expr := ⟨.mk default default .rvalue default {}⟩
instance : Inhabited Stmt := ⟨.null⟩
instance : Inhabited InitStep := ⟨.zero #[]⟩

namespace Expr

/-- The node, as written: a `paren` node is its own. -/
def rawNode : Expr → ExprNode | .mk n _ _ _ _ => n
def ty : Expr → QualType | .mk _ t _ _ _ => t
def cat : Expr → ValueCat | .mk _ _ c _ _ => c
def loc : Expr → SrcPos | .mk _ _ _ l _ => l
def span : Expr → Span | .mk _ _ _ _ s => s

/-- The expression inside any parentheses, and the value of a `sizeof`
expression: what the elaborator sees (`node`). -/
def unparen : Expr → Expr
  | .mk (.paren x) _ _ _ _ => x.unparen
  | .mk (.sizeofExpr _ v) _ _ _ _ => v.unparen
  | e => e

/-- The node inside any parentheses: what the expression is, for the
elaborator, which looks through `paren` nodes (`(e)` is `e` as a value, an
lvalue, a function designator and a null pointer constant). -/
def node (e : Expr) : ExprNode := e.unparen.rawNode

/-- `e` with the span `s`. -/
def withSpan (s : Span) : Expr → Expr
  | .mk n t c l _ => .mk n t c l s

/-- `( e )`, with the span `s` of the parentheses. -/
def paren (e : Expr) (s : Span) : Expr := .mk (.paren e) e.ty e.cat e.loc s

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
