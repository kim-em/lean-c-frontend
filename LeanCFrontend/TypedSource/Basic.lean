/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Ast.Program
import LeanCFrontend.Target
import LeanCFrontend.Util.Sort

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

/-- A designator of `__builtin_offsetof` as written, resolved
(`ExprNode.offsetof`), with its span as written (`span`: the first
designator's is its identifier's; another's from its `.` or `[` to its
name or `]`, #527). -/
inductive OffsetofDesignator where
  /-- `.name` (or the first, `name`): the member `name`, reached through
  the members `path`, each a composite and a member index, the anonymous
  members containing it first. -/
  | member (name : String) (path : Array (Nat × Nat)) (span : Span)
  /-- `[e]`: an index of value `value`, whose expression is the next of
  the node's `indices`. -/
  | index (value : Int) (span : Span)
  deriving Repr, Inhabited, BEq

/-- A generic `libatomic` function (`AtomicLowering`), as typing resolved
it (`Elab.externFunction`): the reference to its declaration, the type the
declaration has and the function's prototype in the libatomic ABI, which
the call has (through a pointer to it when `declared` has none), as for
`BuiltinLowering.libCall`, and whether its calls are `generated`
(`Ast.ExprNode.call`: the helpers of `Ast.generatedHelpers`, #228). -/
structure LibFn where
  fn : VarRef
  declared : FunType
  called : FunType
  generated : Bool
  deriving Repr, BEq, Inhabited

/-- The kinds of temporary object that lowering makes and names
(`TempId`): the hidden bound of a variable length array declarator, the
value of a statement expression computed before its variable length arrays
are freed, the copy of a `va_list` value, the value of a GNU range
designator, and the two of an atomic operation. -/
inductive TempKind where
  | vlaBound
  | stmtExprValue
  | vaList
  | range
  | atomicTmp
  | atomicVal
  deriving Repr, Inhabited, BEq, DecidableEq

/-- The name lowering gives a temporary of the kind, before its number
(`TempId.name?`). -/
def TempKind.base : TempKind → String
  | .vlaBound => "__vla_bound"
  | .stmtExprValue => "__stmt_expr_value"
  | .vaList => "__va_list"
  | .range => "__range"
  | .atomicTmp => "__atomic_tmp"
  | .atomicVal => "__atomic_val"

/-- The letter of the kind in an id (`TempId.key`). -/
def TempKind.code : TempKind → Char
  | .vlaBound => 'b'
  | .stmtExprValue => 'e'
  | .vaList => 'l'
  | .range => 'r'
  | .atomicTmp => 't'
  | .atomicVal => 'v'

/-- The kind whose letter is `c` (`TempKind.code`). -/
def TempKind.ofCode? : Char → Option TempKind
  | 'b' => some .vlaBound
  | 'e' => some .stmtExprValue
  | 'l' => some .vaList
  | 'r' => some .range
  | 't' => some .atomicTmp
  | 'v' => some .atomicVal
  | _ => none

/-- The id of a temporary that lowering makes (`TempKind`), which the tree
has where the AST has the temporary's name: in the temporary's declaration
(`LocalDecl`), in each reference to it (`Ast.VarRef.local`) and, for the
hidden bound of a variable length array, in every type that has the bound
(`Ast.ArrayLen.variable`), in the statement that sets it (`Stmt.vlaBound`)
and in a parameter's `Ast.OuterBound`. It is opaque: `%`, the kind's
letter, the temporary's number in its function and role (`Elab.freshTemp`:
`N`, `sN` in code checked but not evaluated, `fN` outside a function
definition), which lowering names it with (`TempId.name?`,
`TypedSource.Temps`), `@` and the place of its function definition among
the unit's (`%b3@2`). No C identifier and no other generated name has a
`%`. One id is one temporary of the unit, and the same object wherever it
is: a bound shared by the types of several declarations
(`typedef int A[n++]; A a; A b;`) is one id. -/
def TempId.key (k : TempKind) (slot : String) (definition : Nat) : String :=
  "%" ++ k.code.toString ++ slot ++ "@" ++ toString definition

/-- Whether `s` is a number of a temporary in its role (`Elab.freshTemp`):
`N`, `sN`, `fN` or `sfN`. -/
def TempId.isSlot (s : String) : Bool :=
  let ds := if s.startsWith "s" then (s.drop 1).toString else s
  let ds := if ds.startsWith "f" then (ds.drop 1).toString else ds
  !ds.isEmpty && ds.all Char.isDigit

/-- The number and the definition's place of the id `s` (`TempId.key`)
after its kind's letter, if they are an id's. -/
def TempId.parts? (s : String) : Option (String × String) :=
  match (s.drop 2).toString.splitOn "@" with
  | [slot, d] => if TempId.isSlot slot && !d.isEmpty && d.all Char.isDigit then some (slot, d) else none
  | _ => none

/-- The kind of the temporary whose id is `s` (`TempId.key`), if `s` is
one. -/
def TempId.kind? (s : String) : Option TempKind :=
  if s.startsWith "%" && (TempId.parts? s).isSome then TempKind.ofCode? ((s.drop 1).toString.front)
  else none

/-- The name lowering gives the temporary whose id is `s` (`TempId.key`):
its kind's name and its number, `__vla_bound.3`, numbered in its function
and role (issue #405); `none` if `s` is not an id. -/
def TempId.name? (s : String) : Option String :=
  match TempId.kind? s, TempId.parts? s with
  | some k, some (slot, _) => some (k.base ++ "." ++ slot)
  | _, _ => none

/-- The declaration of an automatic object of a function (`Ast.LocalVar`),
where typing made it: a `Stmt.declare` statement, or a field of the node
that makes the object (a compound literal, a hidden bound, a temporary).
A temporary that lowering makes has its id (`TempId`) as its name, which
lowering replaces (`TypedSource.nameTemps`). Lowering builds the AST's
lists of automatic objects from the declarations (`TypedSource.Locals`): `FunctionBody.locals` has every one, and the list
of each block and statement expression those in its scope, each list in
the order of `index`. -/
structure LocalDecl where
  var : LocalVar
  /-- The object's place among the function's automatic objects in the
  order typing made them (from 0), which the AST's lists keep: the order
  of the tree is not that order (`int x = ({ int y; y; }) + (int){1};`
  makes `x`, `y`, then the literal). -/
  index : Nat
  /-- Whether the object is in its scope's list. Three kinds of object are
  in the function's list only (`Ast.FunctionBody.locals`): a variable
  length array object (its storage is allocated by `vlaAlloc` and freed by
  `vlaFree`), an object of a scope that is itself in code typing
  drops (`return sizeof ({ int x; x; });`: the statement expression goes
  with the constant it gives), whose `declare` is at the end of the body,
  and an object of variably modified type made in code typing drops
  (`sizeof ((int (*)[n]){0})`, whose bounds are never set: a block that
  listed it would begin the scope of a variably modified identifier, #509). -/
  inBlock : Bool := true
  /-- Whether the declaration begins the scope of a variably modified
  identifier other than a variable length array, for the jump rules (C11
  6.8.6.1p1): an object of variably modified type that a declaration
  declares, as typing classified its type. Lowering marks it, `vmDecl`
  (`declareAst`). -/
  vmScope : Bool := false
  deriving Repr, Inhabited, BEq

/-- The name of the object a declaration declares. -/
def LocalDecl.name (d : LocalDecl) : String := d.var.name

/-- The value of a pointer constant (C11 6.6p9): what an object's bytes
hold for it (`Ast.DataItem`). -/
inductive PtrConst where
  /-- An integer value (0 for a null pointer). -/
  | int (v : Int)
  /-- The address of `symbol` plus `offset` bytes. -/
  | addr (symbol : String) (offset : Int)
  /-- The address of label `label` of the function whose symbol (or key,
  `linkKey`) is `fn` (`ExprNode.labelAddr`). -/
  | label (fn label : String)
  deriving Repr, Inhabited, BEq, DecidableEq

/-- What lowering makes of an item of a braced list (`InitItem.use`): it
lowers it (`live`), or leaves it out, as later items override every part
of it (`overridden`, C11 6.7.9p19), or as it initialises nothing and
overrides nothing (`noop`: empty braces for a flexible array member of
an object with static storage, which GCC ignores). -/
inductive ItemUse where
  | live
  | overridden
  | noop
  deriving Repr, BEq, DecidableEq, Inhabited

mutual

/-- A typed expression: its node, type, value category and position (as
`Ast.Expr`), and the span of the source construct it was elaborated from
(`Span`; the default for a node the elaborator adds, such as an implicit
conversion, takes its operand's). -/
inductive Expr where
  | mk (node : ExprNode) (ty : QualType) (cat : ValueCat) (loc : SrcPos) (span : Span)
  deriving Repr, BEq

/-- What a builtin call (`ExprNode.builtinCall`) lowers to, as typing
chose it; lowering builds the expression (`Expr.builtinValue`), of the
node's type, category and position, from it and the call's arguments. -/
inductive BuiltinLowering where
  /-- The first argument, or (`some (kind, fromCast, fenvAccess)`) its
  conversion `conv kind` to the node's type (`__builtin_expect`, to
  `long`). -/
  | arg (conv : Option (ConvKind × Bool × Bool))
  /-- The first argument, converted as for `arg`, as the value of a
  statement expression with no objects of its own, after the evaluation of
  the other arguments, in order: `({ (void) b; a; })`, with the
  sequence points of a call around `a` (`__builtin_expect (a, b)` whose
  operands have side effects, whose hint `b`, when it has some, GCC for
  x86-64 evaluates first; `docs/AST.md`, *Builtins*). With `some temp`,
  the first argument is evaluated first, into the temporary `temp` (of the
  node's type), then the others, and the value is the temporary's:
  `({ temp = a; (void) b; temp; })` (GCC for AArch64, which evaluates the
  value first, #538). The node is that statement expression: `Expr.node`
  does not look through it. -/
  | sequencedArg (conv : Option (ConvKind × Bool × Bool)) (temp : Option LocalDecl)
  /-- The integer constant `value` (`__builtin_constant_p`). -/
  | intConst (value : Int)
  /-- The floating constant `bits` (`__builtin_inf`, `__builtin_nan` and
  their variants). -/
  | floatConst (bits : FloatBits)
  /-- A call, with the arguments, of the library function `fn`, whose
  declaration has the type `declared`, with the builtin's prototype
  `called`; through a pointer to `called` when `declared` has no
  prototype, so that the arguments are passed as its parameters (the
  libc string and memory builtins and the object size checking ones). -/
  | libCall (fn : VarRef) (declared called : FunType)
  /-- The atomic operation typing resolved (the atomic builtins), which
  lowering expands (`AtomicLowering`). -/
  | atomic (a : AtomicLowering)
  deriving Repr, BEq

/-- A memory order operand of an atomic operation (`AtomicLowering`): a
constant, or an `int` expression evaluated at run time, which only the
generic `libatomic` functions take. -/
inductive AtomicOrder where
  | const (o : MemOrder)
  | runtime (e : Expr)
  deriving Repr, BEq

/-- An atomic operation as typing resolved it (an atomic builtin call, a
compound assignment, increment or decrement of an atomic object, the read
and the assignment of one that is not lock-free), which lowering expands
(`docs/AST.md`, *The typed source tree* and *Atomic operations*). Typing
made the choices: whether the object is accessed by instructions (a
native node) or through the generic `libatomic` functions (which it
declared, `LibFn`), the conversions of the operands, the sizes and the
orders, constant or computed at run time; and it declared the
temporaries lowering uses (`LocalDecl`, with the ids `TempId` of
`__atomic_tmp` and `__atomic_val`, which lowering names). In
each the operands are typed expressions, stored once; the expansion has
the type and position of the node that holds the choice, and is an
rvalue. -/
inductive AtomicLowering where
  /-- An operation on a lock-free object with constant orders, or outside
  a function, where there are no temporaries: the expression typing made
  of the tree's atomic nodes (`atomicLoad` and the others, with the AST's
  meaning) and its operands, which lowering keeps. -/
  | native (e : Expr)
  /-- A call of the generic `libatomic` function `fn` with the arguments
  `args`, of its parameters' types, without temporaries (the generic
  builtins with their own buffers, `__atomic_is_lock_free`). -/
  | libCall (fn : LibFn) (args : Array Expr)
  /-- A load through `fn` (`__atomic_load`) of the `size` bytes at the
  pointer `p` into the temporary `tmp` of the node's type, whose value is
  the result: `(__atomic_load (size, p, &tmp, order), tmp)`. -/
  | load (fn : LibFn) (p : Expr) (size : Nat) (order : AtomicOrder) (tmp : LocalDecl)
  /-- A store through `fn` (`__atomic_store`) of the value `v` from the
  compound literal `val` initialised with it: `__atomic_store (size, p,
  &(T){v}, order)`, followed, when `value`, by a read of the literal (the
  value of an assignment). -/
  | store (fn : LibFn) (p v : Expr) (size : Nat) (order : AtomicOrder) (val : LocalDecl) (value : Bool)
  /-- An exchange through `fn` (`__atomic_exchange`): `(__atomic_exchange
  (size, p, &(T){v}, &tmp, order), tmp)`, the literal named `val`. -/
  | exchange (fn : LibFn) (p v : Expr) (size : Nat) (order : AtomicOrder) (val tmp : LocalDecl)
  /-- A compare-exchange through `fn` (`__atomic_compare_exchange`) with
  the pointer `e` to the expected value: `__atomic_compare_exchange (size,
  p, e, &(T){d}, success, failure)`, the literal named `val`. -/
  | compareExchange (fn : LibFn) (p e d : Expr) (size : Nat) (success failure : AtomicOrder) (val : LocalDecl)
  /-- A read-modify-write `op` of an object that is not lock-free, `obj`,
  with the operand `v`, as a compare-exchange loop through `load` and
  `cas` (`__atomic_load`, `__atomic_compare_exchange`; `docs/AST.md`,
  *Atomic operations*), with the temporaries `orderTmp` (for an order
  computed at run time), `ptrTmp` (the object's address, when `obj` is not
  a named object), `valTmp` (the operand, when it is not a constant),
  `old` and `new`. `byElements`: for `ptrAdd` without `address`, the
  update is `ptrCompoundAssign` (otherwise through `char *`). -/
  | rmwLoop (load cas : LibFn) (op : AtomicRMWOp) (obj v : Expr) (fetchOld : Bool) (order : AtomicOrder)
      (size : Nat) (byElements : Bool) (orderTmp ptrTmp valTmp : Option LocalDecl) (old new : LocalDecl)
  /-- `__sync_bool_compare_and_swap (p, old, new)` (and, when `writeBack`,
  `__sync_val_compare_and_swap`) on `obj`: a compare-exchange whose
  expected value is the compound literal `val` initialised with `old`,
  the native node, or (`lib`: the function, the size and the literal of
  `new`) through `__atomic_compare_exchange`; with `writeBack`, followed
  by the literal's value. -/
  | syncCas (obj old new : Expr) (writeBack : Bool) (val : LocalDecl) (lib : Option (LibFn × Nat × LocalDecl))
  /-- `__sync_val_compare_and_swap` on an object that is not lock-free: a
  load, then a compare-exchange loop through `load` and `cas`, of the
  object at `p` and the desired value `d` (stored into the temporary
  `dTmp` unless it is one), reading into the temporary `v`, while `eq`
  (`v == e`, for the expected value `e`, as typing made it) holds. -/
  | syncValLoop (load cas : LibFn) (p d : Expr) (size : Nat) (dTmp : Option LocalDecl) (v : LocalDecl)
      (eq : Expr)
  /-- The operands `ops` evaluated unsequenced with each other, in the
  order of the builtin's arguments, before `inner` (which reads them): each
  with a temporary is stored into it, each other only evaluated:
  `(void)(L1 + ... + Ln), inner`, the leaves in GCC's order of evaluation
  of the target (`Elab.bindUnseq`). -/
  | unseq (ops : Array (Expr × Option LocalDecl)) (inner : AtomicLowering)
  /-- `pre, inner`: an evaluation (already converted to `void`) before the
  operation. -/
  | withPre (pre : Expr) (inner : AtomicLowering)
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
  /-- `__builtin_offsetof (type, designators)` as written: the type, the
  designators resolved, the typed index expressions of the `index`
  designators in order, and `value`, the offset as a constant of type
  `size_t`, whose type, category and position the node has. Lowering
  gives `value`. -/
  | offsetof (type : QualType) (designators : Array OffsetofDesignator) (indices : Array Expr) (value : Expr)
  /-- `__builtin_types_compatible_p (a, b)` as written: the two types, the
  hidden bounds of the variable length array declarators of each (each
  bound's name and its size expression, typed and not evaluated; an empty
  name for the operand of a `typeof` of variably modified type), and
  `value`, the result, the `int` constant 1 or 0, whose type, category and
  position the node has. Lowering gives `value`. -/
  | typesCompatible (a b : QualType) (aBounds bBounds : Array (String × Expr)) (value : Expr)
  /-- GNU `__alignof__ e` of an expression as written: the operand
  `operand`, typed and not evaluated, and `value`, the alignment typing
  gave it (an `alignofType` node, or an integer constant of type `size_t`),
  whose type, category and position the node has. Lowering, `Expr.node`
  and `Expr.rawNode` see `value` (#503). -/
  | alignofExpr (operand value : Expr)
  /-- A type name's variable length array bounds as written that are not
  evaluated (C11 6.7.6.2p5 leaves that unspecified, and they are not), in
  `sizeof` or `_Alignof` of a type that is not a variable length array
  (`sizeof (int (*)[++n])`) or a cast in a static initialiser: each
  bound's name and its size expression, typed and not evaluated (an empty
  name for the operand of a `typeof` of variably modified type, as
  `typesCompatible`'s), and the expression `e` they are written in, whose
  type, category and position the node has. Lowering, `Expr.node` and
  `Expr.rawNode` see `e` (#503). -/
  | unevaluatedBounds (bounds : Array (String × Expr)) (e : Expr)
  /-- An expression as written, `written`, typed and not evaluated, that
  typing folded to `value`, whose type, category and position the node
  has (#508): a read of a named constant (a C23 `constexpr` object, or a
  member of one) folded to its value, a complex `*` or `/` (or
  `__builtin_complex`) of constants folded to a complex constant, and the
  final expression of a statement expression that GCC folds to an lvalue
  (`({ (0, x); })`, `({ 1 ? x : f (); })`), whose `value` is that lvalue,
  an operand of `written` (so held twice). Lowering, `Expr.node` and
  `Expr.rawNode` see `value`. -/
  | folded (written value : Expr)
  /-- The arguments as written of a builtin call that typing folded into
  `e` (the call as typing made it, whose type, category and position the
  node has), typed and not evaluated, in order (#508): the constant memory
  orders and `weak` flags of the atomic builtins, the size and pointer of
  a lock-free query folded to a constant (the size alone when only it is
  folded), the type of `__builtin_object_size` and
  `__builtin_dynamic_object_size`, the alignment and maximum of
  `__builtin_alloca_with_align` and `__builtin_alloca_with_align_and_max`,
  and the parameter `va_start` names (before C23). Lowering, `Expr.node`
  and `Expr.rawNode` see `e`. -/
  | foldedArgs (args : Array Expr) (e : Expr)
  /-- GNU `__extension__ e` as written (GCC manual, *Alternate Keywords*),
  which changes only diagnostics: the node has `e`'s type, category and
  position. Lowering, `Expr.node` and `Expr.rawNode` see `e` (#508). -/
  | extension (e : Expr)
  /-- Unary `+ e` as written (C11 6.5.3.3p2): `e` is the operand after the
  integer promotions, whose type, category and position the node has.
  Lowering, `Expr.node` and `Expr.rawNode` see `e` (#508). -/
  | plus (e : Expr)
  /-- A call of a builtin, or of `alloca`, whose name is written inside
  parentheses, or after `&` or `*` (`(__atomic_load_n) (p, 0)`, `(&alloca)
  (n)`), as written: the operators around the name (`paren`, `addrOf` or
  `deref`, each with its span, outermost first, as
  `WrittenPart.attrName`'s), and `e`, the call typing made, whose type,
  category and position the node has (a builtin's name has no node of its
  own: the call's names it). Lowering, `Expr.node` and `Expr.rawNode` see
  `e` (#514). -/
  | calleeWrappers (wrappers : Array (String × Span)) (e : Expr)
  /-- A compound literal outside a function (C11 6.5.2.5p5, static
  storage) as written: `e`, the reference to the object typing made for
  it (a `var` of a global of linkage none, whose initialiser is its entry
  of `Program.globalInits`), whose type, category and position the node
  has. Lowering, `Expr.node` and `Expr.rawNode` see `e` (#514). -/
  | staticCompoundLit (e : Expr)
  /-- GNU `__real__ x` or `__imag__ x` (`imag`) of an operand `x` of real
  type as written (GCC manual, *Complex Numbers*): `e` is what typing
  made, `x` itself for `__real__`, and for `__imag__` a zero of its type,
  after `(void) x` when `x` has side effects, and otherwise a `folded`
  node of `x` and the zero. The node has `e`'s type, category and
  position. Lowering, `Expr.node` and `Expr.rawNode` see `e` (#514). -/
  | realImag (imag : Bool) (e : Expr)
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
  operation), as written: its evaluated arguments `args`, typed; the
  arguments written after them that are typed and checked but not
  evaluated, `unevaluated` (the hint of `__builtin_expect`, the operand of
  `__builtin_constant_p`, the payload string of `__builtin_nan` and its
  variants, as a generic selection's other associations are);
  and what typing chose that it lowers to, `lowering`
  (`BuiltinLowering`), from which lowering builds the expression
  (`Expr.builtinValue`), whose type, category and position are the
  node's. Each argument is stored once. An atomic builtin has no
  arguments here: they are in its `AtomicLowering`. Lowering, and
  `Expr.node`, see that expression (for an atomic builtin, only a native
  one's: `Expr.node` of another is the node itself). -/
  | builtinCall (name : String) (args unevaluated : Array Expr) (lowering : BuiltinLowering)
  /-- A compound assignment (`op` is `"+="` and the like) or an increment
  or decrement (`"++x"`, `"--x"`, `"x++"`, `"x--"`) of an atomic object,
  as written (C11 6.5.16.2p3, 6.5.2.4p2): the object `lhs` and the operand
  `rhs` (an rvalue; `none` for `++` and `--`), and `value`, the atomic
  read-modify-write typing resolved (`AtomicLowering`), whose expansion
  has the node's type, category and position. Lowering expands `value`;
  `Expr.node` sees a native one's expression. -/
  | atomicCompound (op : String) (lhs : Expr) (rhs : Option Expr) (value : AtomicLowering)
  /-- The read (lvalue conversion) or the assignment of an atomic object
  that is not lock-free, as typing resolved it, which lowering expands
  (`AtomicLowering`: a `load` or a `store` with its value). -/
  | atomicOp (a : AtomicLowering)
  | vlaSizeofExpr (operand size : Expr) (evaluate : Bool)
  | var (v : VarRef)
  | intConst (value : Int)
  /-- An enumeration constant as written: its name and its value, which
  lowering gives as `intConst value` (`Expr.node` sees that node). -/
  | enumConst (name : String) (value : Int)
  | floatConst (v : FloatBits)
  | complexConst (re im : FloatBits)
  | stringLit (symbol : String)
  | sizeofType (operand : QualType) (value : Nat) (erasedVM : Bool)
  | alignofType (operand : QualType) (value : Nat) (erasedVM : Bool)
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
  /-- A conversion, as `Ast.ExprNode.conv` (`replaced`, there). -/
  | conv (kind : ConvKind) (e : Expr) (fromCast : Bool) (fenvAccess : Bool) (replaced : List ConvKind)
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
  | labelAddr (function : String) (label : String)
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
  /-- As `Ast.ExprNode.call`, `generated` included. -/
  | call (fn : Expr) (args : Array Expr) (fnType : FunType) (generated : Bool)
  | builtin (b : Builtin) (args : Array Expr) (name : String) (fenvAccess : Bool)
  | vaArg (ap : Expr)
  /-- A compound literal (C11 6.5.2.5), the automatic object `name` with
  its initialiser as written (`Init`), and its declaration (`none` for
  one typing read back from the AST, `Init.steps`, which is declared
  where it was made, and for one of a parameter declarator outside a
  function, `int (*a)[(int){n}]`, declared at the start of the body by a
  `declare` statement when the definition's entry evaluates it, #510);
  lowering gives its steps. -/
  | compoundLit (name : String) (init : Init) (decl : Option LocalDecl)
  /-- A statement expression (GCC manual, *Statement Exprs*): a block of
  its own, the scope `scope` of its function (`Stmt.block`), whose objects
  are the declarations in it (`LocalDecl`), but for the hidden bounds of
  its value's variably modified type, which are read after it and are in
  the enclosing scope's list. An lvalue when, as in GCC, it is the lvalue
  that is its value (`Elab.stmtExprKeepsLvalue`: its body has only null
  statements): the elaborator looks through it (`Expr.node`) and lowering
  removes it, as it does parentheses. -/
  | stmtExpr (scope : Nat) (body : Array Stmt) (value : Option Expr)
  /-- The value of a statement expression whose body allocates variable
  length arrays (only as its `value`), which is computed before lowering
  frees them (`LowerCtx.freeing`): the rvalue `e`, converted as typing
  chose (a bit-field's value to GCC's type of the field), and the
  declaration of the temporary `temp` (`__stmt_expr_value`, `TempId`) of
  its type that holds it, and the body's statements `after` it (the null
  statements, pragmas and static assertions after the value's expression
  statement, elaborated after it, and the declarations of the objects
  typing dropped, `Elab.closeScope`). Lowering ends the body with the
  temporary's initialisation from `e`, then `after`, and reads the
  temporary as the value (`ExprNode.toAst`). -/
  | stmtExprValue (e : Expr) (temp : LocalDecl) (after : Array Stmt)
  /-- A `va_list` value that is not an lvalue (`va_copy (d, get ())`) on a
  target whose `va_list` is a structure (AArch64), whose address the
  builtin passes: the value `e`, and the declaration of the temporary
  `temp` (`__va_list`, `TempId`) that lowering stores it into, a compound
  literal initialised with it (`ExprNode.toAst`). The node is that
  object, an lvalue of `e`'s unqualified type. -/
  | vaListCopy (e : Expr) (temp : LocalDecl)
  | atomicLoad (obj : Expr) (order : MemOrder) (buffer : Bool)
  | atomicStore (obj val : Expr) (order : MemOrder) (buffer : Bool)
  | atomicExchange (obj val : Expr) (order : MemOrder) (buffer : Bool)
  | atomicRMW (op : AtomicRMWOp) (obj val : Expr) (fetchOld : Bool) (order : MemOrder)
  | atomicCompareExchange (obj expected desired : Expr) (weak : Bool) (success failure : MemOrder)
      (buffer writeBack : Bool)
  | atomicFence (order : MemOrder)
  | atomicSignalFence (order : MemOrder)
  deriving Repr, BEq
/-- A designator as written (C11 6.7.9p6–7; a GNU range, GCC manual,
*Designated Inits*), in an initialiser list's item (`InitItem`).
Each has its span as written (`span`: from its `.` or `[` to its name or
`]`, #527). -/
inductive Designator where
  /-- `.name`, at `loc`. -/
  | member (name : String) (loc : SrcPos) (span : Span)
  /-- `[e]`: the constant expression, typed, and its value. -/
  | index (e : Expr) (value : Nat) (span : Span)
  /-- `[lo ... hi]`: the constant expressions, typed, and their values. -/
  | range (lo hi : Expr) (loValue hiValue : Nat) (span : Span)
  deriving Repr, BEq

/-- An initialiser as written (C11 6.7.9), of an automatic object, a
compound literal or an object with static storage: its braced lists with
their items in order, each with its designators and the subobject typing
resolved it to, the items that later ones override included (6.7.9p19).
Each explicit initialiser has its position in the initialiser list (`key`,
increasing in list order), from which lowering orders the steps
(`docs/AST.md`, *Initialisers*). Lowering resolves it (`TypedSource.Resolve`):
it applies the items in order, a later one replacing what an earlier one
gave the same subobject, and so never evaluates an overridden one. -/
inductive Init where
  /-- No initialiser: zero (a block-scope `static` object without one). -/
  | none
  /-- Empty braces (C23 6.7.10p11): zero, at their place in the list; the
  position and span of the braces. -/
  | empty (key : Nat) (loc : SrcPos) (span : Span)
  /-- A scalar, or a whole structure or union: the value, converted to the
  subobject's unqualified type. -/
  | expr (e : Expr) (key : Nat)
  /-- In the initialiser of an object with static storage, a scalar that
  initialises a part of the object, as `expr`, with the value typing
  folded it to (C11 6.6), the AST's scalar (`Ast.StaticInit.scalar`): an
  arithmetic constant, or an address constant with the conditions on its
  path folded. `pointer` is the value of the address constant the object
  stores (for a pointer, an integer of pointer width converted from one,
  or a pointer converted to `_Bool`), `none` for an arithmetic constant. An
  overridden scalar is not folded: it is an `expr`. -/
  | scalar (e : Expr) (value : Ast.Expr) (pointer : Option PtrConst) (key : Nat)
  /-- The value of a GNU range designator that has side effects or reads
  an object (`[lo ... hi] = e`), evaluated once (GCC manual, *Designated
  Inits*) into the temporary `temp`, an automatic object typing declared
  (its declaration, whose name is its id, `TempId`, `__range`; the declaration of one whose range later designators
  override entirely is a `Stmt.declare` of the block), which every element
  of the range then reads: lowering assigns it at the first piece of the
  range in layout order that later designators leave, and reads it at the
  others, so that `e` is stored once. -/
  | rangeValue (temp : LocalDecl) (e : Expr) (key : Nat)
  /-- A character array initialised from a string literal: the literal as
  written (`e`, with any parentheses around it, `char s[] = (("abc"));`,
  typed and not evaluated: its string is in the source-only storage,
  `SourceOnly.strings`, #503), and its code units (with the terminating
  null character, which may not fit), which lowering stores. -/
  | string (e : Expr) (units : Array Nat) (key : Nat)
  /-- A braced list (`{ ... }`, not empty) for an aggregate, or for a
  scalar or a character array from a string literal in braces: its items in
  list order, and the position and span of the braces. (The reads of the
  parts of a compound literal that a later designator overrides in part,
  `Elab.splitWrittenForm`, are a list too, with the span of the read the
  item has as written, and none for the lists inside it, #527.) -/
  | list (items : Array InitItem) (loc : SrcPos) (span : Span)
  /-- A compound literal of the object's type as its initialiser
  (`T s = (T){ .x = 1 };`), which GCC takes as the literal's braced list,
  an extension: the literal's type name (`type`, the typedef names in it
  kept, `QualType.written`), its position and span, and the list (or the
  empty braces of `(T){}`, C23 6.7.10, #533) as an initialiser of the
  object (`init`), which lowering lowers as if it were written alone. -/
  | compound (type : QualType) (loc : SrcPos) (span : Span) (init : Init)
  /-- Steps already made, which lowering keeps, in order: the initialiser
  of a compound literal of an AST expression that typing reads back
  (`Expr.ofAst`, a named constant's value). -/
  | steps (steps : Array InitStep)
  deriving Repr, BEq

/-- An item of a braced list (`Init.list`): its designators as written
(none for an item placed by the list's cursor, C11 6.7.9p17), the
subobject typing resolved it to (`path`: from the list's object, a step
`(lo, hi)` naming the elements `lo` to `hi` of an array, or the member `lo`
of a structure or union, `lo = hi`; deeper than the designators where
braces are elided, 6.7.9p20, and anonymous members are crossed), its
initialiser, and whether lowering lowers it (`use`), so that nothing of an
item left out is lowered; and, as written, the item's span (`span`: from
its first designator, or its initialiser, to the end of its initialiser;
empty for an item of a split read, `Elab.splitWrittenForm`, which is not
written) and its designator list's (`designatorList`: from the first
designator to the last, without the `=`; none for an item without
designators), #530. -/
inductive InitItem where
  | mk (designators : Array Designator) (path : Array (Nat × Nat)) (init : Init) (use : ItemUse)
      (span : Span) (designatorList : Option Span)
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
  with its steps, each of which evaluates its value where it stands, a
  value that names the object (`int a[2] = { 1, a[0] }`) included
  (`docs/AST.md`, *Initialisers*). -/
  | initObject (name : String) (type : QualType) (init : Init)
  /-- A block (C11 6.8.2p2, and the blocks of 6.8.4p3 and 6.8.5p5): a
  scope, whose objects are the declarations in it, not in a block or
  statement expression inside it (`LocalDecl`). `scope` numbers the
  scopes of a function, in the order typing opened them, from 1 (the
  body's block; 0 for a block that typing reads back from the AST, which
  has no objects): a block or statement expression in a value that the
  tree holds more than once has its number at each copy. -/
  | block (scope : Nat) (body : Array Stmt)
  /-- Statements in sequence where one statement is written, in the
  enclosing scope (a `#pragma` before a statement): lowering gives a block
  without objects. -/
  | seq (body : Array Stmt)
  /-- The declaration of an automatic object (`LocalDecl`) that no node
  holds: an object declared by a declaration, a variable length array
  object (before its `vlaObject`), the value temporary of a statement
  expression, a bound of a parameter's type name, and an object made in
  code that typing drops (a constant expression, `int a[sizeof (int){1}];`,
  an unevaluated `typeof` operand, an overridden initialiser, an unused
  range temporary), declared at the end of the scope it was made in, or of
  the body when that scope is dropped too (`LocalDecl.inBlock`). Lowering
  removes it. -/
  | declare (d : LocalDecl)
  /-- `if (c) t else e`: `e` is `none` when no `else` is written, and a
  written `else ;` is `some null` (#527). Lowering gives the AST's `ite`
  with a null statement for an omitted `else`. -/
  | ite (c : Expr) (t : Stmt) (e : Option Stmt)
  | while (c : Expr) (body : Stmt)
  | doWhile (body : Stmt) (c : Expr)
  | «for» (cond : Option Expr) (step : Option Expr) (body : Stmt) (init : ForInit)
  | switch (e : Expr) (body : Stmt)
  | case (lo hi : Int) (s : Stmt)
  | default (s : Stmt)
  | label (name : String) (s : Stmt)
  | goto (name : String)
  | computedGoto (target : Expr)
  | «break»
  | «continue»
  /-- `return e;` or `return;`. In a function returning `void`, `e` may be
  an expression of type `void` (a GNU extension), which lowering gives as
  `e; return;`, in a block without objects (#527: the tree keeps the
  `return` as written). -/
  | ret (e : Option Expr)
  | null
  /-- As `Ast.Stmt.vlaBound`, the bound by its id (`TempId`; by its name
  for one the source names, a `__vla_bound_N` object of the `--emit=c`
  output, and for one read back from the AST), with the declaration of
  the bound (`none` for a bound of a parameter's type name, declared at
  the start of the body by a `declare` statement, and for one read back
  from the AST). -/
  | vlaBound (bound : String) (size : Expr) (decl : Option LocalDecl)
  /-- The evaluation of the operand of `typeof` of variably modified type
  (C23 6.7.2.5p2), among the bounds of the declaration or type name it is
  in: the operand as written (typed, without lvalue conversion or decay),
  and `value`, `(void) operand`, the expression lowering evaluates. -/
  | typeofOperand (operand value : Expr)
  /-- As `Ast.Stmt.vlaAlloc` (only in a block typing reads back from the
  AST, `Stmt.ofAst`: typing gives `vlaObject`). -/
  | vlaAlloc (name : String) (size : Expr) (align : Nat)
  /-- The declaration of the variable length array object `name` of type
  `type` (C11 6.7.6.2p4), allocated with the alignment `align` when it is
  reached, at the position `loc`: lowering gives the `vlaAlloc` of its size,
  computed from the type's hidden bounds and lengths (`docs/AST.md`,
  *Variably modified types*), its innermost element that is not a variable
  length array having the size `elemSize`. -/
  | vlaObject (name : String) (type : QualType) (elemSize align : Nat) (loc : SrcPos)
  /-- As `Ast.Stmt.vmStatic`: the declaration of a block-scope `static`
  object of variably modified type, whose global (`symbol`, of linkage
  none) typing made with the type lowered (`docs/AST.md`, *Variably
  modified types*), with the type `type` as declared. -/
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
instance : Inhabited AtomicLowering := ⟨.native default⟩

/-- The span of a designator as written. -/
def Designator.span : Designator → Span
  | .member _ _ sp | .index _ _ sp | .range _ _ _ _ sp => sp

def InitItem.designators : InitItem → Array Designator | .mk ds _ _ _ _ _ => ds
def InitItem.path : InitItem → Array (Nat × Nat) | .mk _ p _ _ _ _ => p
def InitItem.init : InitItem → Init | .mk _ _ i _ _ _ => i
def InitItem.use : InitItem → ItemUse | .mk _ _ _ u _ _ => u
/-- The item's span as written (`InitItem.mk`). -/
def InitItem.span : InitItem → Span | .mk _ _ _ _ sp _ => sp
/-- The span of the item's designator list as written (`InitItem.mk`). -/
def InitItem.designatorList : InitItem → Option Span | .mk _ _ _ _ _ dl => dl
/-- Whether lowering leaves the item out (`ItemUse`). -/
def InitItem.leftOut (it : InitItem) : Bool := it.use != .live

/-- Whether an initialiser is `none` (not explicitly initialised). -/
def Init.isNone : Init → Bool
  | .none => true
  | _ => false

/-- `i` with `f` applied to each of its expressions (`g` to its steps,
`v` to each folded value and pointer constant, `d` to each range
temporary's declaration, `q` to a compound literal's type), those of its
designators and of the items lowering leaves out included; with `live`,
only those lowering lowers, the designators and the items left out being
kept as they are. -/
partial def Init.mapM {m : Type → Type} [Monad m] (f : Expr → m Expr) (g : InitStep → m InitStep)
    (v : Ast.Expr → Option PtrConst → m (Ast.Expr × Option PtrConst) := fun x p => pure (x, p))
    (d : LocalDecl → LocalDecl := id) (live : Bool := false) (q : QualType → QualType := id) : Init → m Init
  | .none => pure .none
  | .empty k l s => pure (.empty k l s)
  | .expr e k => return .expr (← f e) k
  | .scalar e x p k => do
    let e ← f e
    let (x, p) ← v x p
    return .scalar e x p k
  | .rangeValue t e k => return .rangeValue (d t) (← f e) k
  -- (The literal as written is not lowered: only the code units are.)
  | .string e us k => return .string (← if live then pure e else f e) us k
  | .steps ss => return .steps (← ss.mapM g)
  | .list items l s => return .list (← items.mapM fun it@(.mk ds p i o isp dl) => do
      if live then
        if o != .live then return it
        return .mk ds p (← Init.mapM f g v d live q i) o isp dl
      let ds ← ds.mapM fun
        | .member n l sp => pure (.member n l sp)
        | .index e k sp => return .index (← f e) k sp
        | .range lo hi a b sp => return .range (← f lo) (← f hi) a b sp
      return .mk ds p (← Init.mapM f g v d live q i) o isp dl) l s
  | .compound t l s i => return .compound (q t) l s (← Init.mapM f g v d live q i)

/-- `i` with the position and span of its braces `loc` and `span`, if it
is a braced list or empty braces: those of a compound literal's list,
which typing types as the literal's (`Init.compound`). -/
def Init.atBraces (loc : SrcPos) (span : Span) : Init → Init
  | .list items _ _ => .list items loc span
  | .empty k _ _ => .empty k loc span
  | i => i

/-- `Init.mapM` in `Id`. -/
@[inline] def Init.map (f : Expr → Expr) (g : InitStep → InitStep)
    (v : Ast.Expr → Option PtrConst → Ast.Expr × Option PtrConst := fun x p => (x, p))
    (d : LocalDecl → LocalDecl := id) (live : Bool := false) (q : QualType → QualType := id) (i : Init) : Init :=
  Id.run (i.mapM (pure ∘ f) (pure ∘ g) (fun x p => pure (v x p)) d live q)

/-- Fold `f` over the leaves of `i` that lowering lowers (not those of
the items it leaves out), in list order. -/
partial def Init.foldLive {σ : Type} (f : σ → Init → σ) (acc : σ) : Init → σ
  | .list items _ _ => items.foldl (fun acc it => if it.leftOut then acc else Init.foldLive f acc it.init) acc
  | .compound _ _ _ i => Init.foldLive f acc i
  | i => f acc i

/-- Whether a statement is a `vlaBound` (which lowering makes a
`vlaBoundExpr` in a `vmTypeName`; any other, a comma operator). -/
def Stmt.isVlaBound : Stmt → Bool
  | .vlaBound .. => true
  | _ => false


namespace Expr

/-- The node, as written: a `paren` node is its own. An enumeration
constant is the node of its value (`intConst`), as the elaborator reads it
(its name is only for the readers of the tree, #487), and `__alignof__` of
an expression and an expression with unevaluated bounds (`alignofExpr`,
`unevaluatedBounds`) are the node of the expression typing made for them
(#503), as are an expression as written that typing folded and a builtin
call with folded arguments (`folded`, `foldedArgs`, #508), and
`__extension__`, unary `+`, the operators around a builtin's name, a
compound literal outside a function and `__real__` and `__imag__` of a
real operand (`extension`, `plus`, `calleeWrappers`, `staticCompoundLit`,
`realImag`, #508, #514): through any number of them. `ownNode` is the node itself. -/
def rawNode : Expr → ExprNode
  | .mk (.enumConst _ v) _ _ _ _ => .intConst v
  -- (The value of `__alignof__ e`, an expression with unevaluated bounds,
  -- a folded expression and a builtin call with folded arguments, as the
  -- elaborator made them before the tree kept them, #503, #508.)
  | .mk (.alignofExpr _ v) _ _ _ _ | .mk (.unevaluatedBounds _ v) _ _ _ _
  | .mk (.folded _ v) _ _ _ _ | .mk (.foldedArgs _ v) _ _ _ _
  | .mk (.extension v) _ _ _ _ | .mk (.plus v) _ _ _ _
  | .mk (.calleeWrappers _ v) _ _ _ _ | .mk (.staticCompoundLit v) _ _ _ _
  | .mk (.realImag _ v) _ _ _ _ => v.rawNode
  | .mk n _ _ _ _ => n
termination_by e => sizeOf e
/-- The node itself, as typing made it: unlike `rawNode`, an enumeration
constant's, `__alignof__`'s of an expression, that of an expression with
unevaluated bounds, of a folded expression and of a builtin call with
folded arguments (`alignofExpr`, `unevaluatedBounds`, `folded`,
`foldedArgs`), for the readers of the tree as written. -/
def ownNode : Expr → ExprNode | .mk n _ _ _ _ => n
def ty : Expr → QualType | .mk _ t _ _ _ => t
def cat : Expr → ValueCat | .mk _ _ c _ _ => c
def loc : Expr → SrcPos | .mk _ _ _ l _ => l
def span : Expr → Span | .mk _ _ _ _ s => s

/-- The expression a builtin call with the evaluated arguments `args`,
of type `ty`, category `cat`, position `loc` and span `span`, lowers to,
for typing's choice `l` (`ExprNode.builtinCall`). For `arg none`, the
first argument itself. -/
def builtinValue (l : BuiltinLowering) (args : Array Expr) (ty : QualType) (cat : ValueCat)
    (loc : SrcPos) (span : Span) : Expr :=
  match l with
  | .arg none => args[0]?.getD (.mk (.intConst 0) ty cat loc span)
  | .arg (some (k, f, fa)) =>
    .mk (.conv k (args[0]?.getD (.mk (.intConst 0) ty cat loc span)) f fa []) ty cat loc span
  -- (Not reached from `unparen`, which stops at the node: the value
  -- without its statement expression.)
  | .sequencedArg none _ => args[0]?.getD (.mk (.intConst 0) ty cat loc span)
  | .sequencedArg (some (k, f, fa)) _ =>
    .mk (.conv k (args[0]?.getD (.mk (.intConst 0) ty cat loc span)) f fa []) ty cat loc span
  | .intConst v => .mk (.intConst v) ty cat loc span
  | .floatConst b => .mk (.floatConst b) ty cat loc span
  | .libCall fn declared called =>
    let fty : QualType := .ofType (.function declared)
    let fe : Expr := .mk (.conv .functionDecay (.mk (.var fn) fty .lvalue loc {}) false false [])
      (.ofType (.pointer fty)) .rvalue loc {}
    let fe := if declared.prototyped then fe else
      .mk (.conv .pointerToPointer fe true false []) (.ofType (.pointer (.ofType (.function called)))) .rvalue loc {}
    -- Not generated (#228): `Elab.externCall` sets the flag on the calls of
    -- the libatomic helpers it makes this way.
    .mk (.call fe args (if declared.prototyped then declared else called) false) ty cat loc span
  | .atomic (.native v) => v
  -- (Not reached: `unparen` stops at an atomic operation's node.)
  | .atomic _ => .mk (.intConst 0) ty cat loc span

/-- The expression inside any parentheses, the value of a `sizeof`
expression, of `__alignof__` of an expression, of `__builtin_offsetof` and
of `__builtin_types_compatible_p`, an expression with unevaluated bounds,
the value of a folded expression, a builtin call with folded arguments,
the selected association of a generic selection, what a builtin call
lowers to (`builtinValue`), the expression of a native atomic
operation and the value of a statement expression that is an lvalue
(`ExprNode.stmtExpr`): what the elaborator sees (`node`). An atomic operation that
lowering expands is its own node. -/
def unparen : Expr → Expr
  | .mk (.paren x _) _ _ _ _ => x.unparen
  | .mk (.sizeofExpr _ v) _ _ _ _ => v.unparen
  | .mk (.offsetof _ _ _ v) _ _ _ _ => v.unparen
  | .mk (.typesCompatible _ _ _ _ v) _ _ _ _ => v.unparen
  | .mk (.alignofExpr _ v) _ _ _ _ => v.unparen
  | .mk (.unevaluatedBounds _ v) _ _ _ _ => v.unparen
  | .mk (.folded _ v) _ _ _ _ => v.unparen
  | .mk (.foldedArgs _ v) _ _ _ _ => v.unparen
  | .mk (.extension v) _ _ _ _ => v.unparen
  | .mk (.plus v) _ _ _ _ => v.unparen
  | .mk (.calleeWrappers _ v) _ _ _ _ => v.unparen
  | .mk (.staticCompoundLit v) _ _ _ _ => v.unparen
  | .mk (.realImag _ v) _ _ _ _ => v.unparen
  | .mk (.generic _ x _ _ _) _ _ _ _ => x.unparen
  | e@(.mk (.builtinCall _ as _ (.arg none)) _ _ _ _) =>
    if h : 0 < as.size then as[0].unparen else e
  | .mk (.builtinCall _ _ _ (.atomic (.native v))) _ _ _ _ => v.unparen
  | e@(.mk (.builtinCall _ _ _ (.sequencedArg ..)) _ _ _ _) => e
  | e@(.mk (.builtinCall _ _ _ (.atomic _)) _ _ _ _) => e
  | .mk (.builtinCall _ as _ l) t c loc s => builtinValue l as t c loc s
  | .mk (.atomicCompound _ _ _ (.native v)) _ _ _ _ => v.unparen
  | .mk (.stmtExpr _ _ (some v)) _ .lvalue _ _ => v.unparen
  | e => e
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := Array.sizeOf_getElem as 0 h; omega)

/-- The node inside any parentheses: what the expression is, for the
elaborator, which looks through `paren` nodes (`(e)` is `e` as a value, an
lvalue, a function designator and a null pointer constant). -/
@[inline] def node (e : Expr) : ExprNode :=
  match e.rawNode with
  | .paren .. | .sizeofExpr .. | .offsetof .. | .typesCompatible .. | .generic .. | .builtinCall ..
  | .atomicCompound .. | .stmtExpr .. => e.unparen.rawNode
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

/-- `o` with `f` applied to its expression, if it has one. -/
def AtomicOrder.mapM {m : Type → Type} [Monad m] (f : Expr → m Expr) : AtomicOrder → m AtomicOrder
  | .const o => pure (.const o)
  | .runtime e => return .runtime (← f e)

/-- An atomic operation with `f` applied to each of its operands (in the
order of `AtomicLowering.operands`), `g` to each function it calls, `h` to
its read-modify-write operation and `k` to the declaration of each
temporary. -/
def AtomicLowering.mapM {m : Type → Type} [Monad m] (f : Expr → m Expr) (g : LibFn → LibFn := id)
    (h : AtomicRMWOp → AtomicRMWOp := id) (k : LocalDecl → LocalDecl := id) : AtomicLowering → m AtomicLowering
  | .native e => return .native (← f e)
  | .libCall fn args => return .libCall (g fn) (← args.mapM f)
  | .load fn p sz o t => return .load (g fn) (← f p) sz (← o.mapM f) (k t)
  | .store fn p v sz o val value => return .store (g fn) (← f p) (← f v) sz (← o.mapM f) (k val) value
  | .exchange fn p v sz o val t => return .exchange (g fn) (← f p) (← f v) sz (← o.mapM f) (k val) (k t)
  | .compareExchange fn p e d sz s fo val =>
    return .compareExchange (g fn) (← f p) (← f e) (← f d) sz (← s.mapM f) (← fo.mapM f) (k val)
  | .rmwLoop l c op obj v old o sz be ot pt vt oldT newT =>
    return .rmwLoop (g l) (g c) (h op) (← f obj) (← f v) old (← o.mapM f) sz be (ot.map k) (pt.map k)
      (vt.map k) (k oldT) (k newT)
  | .syncCas obj old new wb val lib =>
    return .syncCas (← f obj) (← f old) (← f new) wb (k val) (lib.map fun (fn, sz, t) => (g fn, sz, k t))
  | .syncValLoop l c p d sz dt v eq =>
    return .syncValLoop (g l) (g c) (← f p) (← f d) sz (dt.map k) (k v) (← f eq)
  | .unseq ops inner => return .unseq (← ops.mapM fun (e, t) => return (← f e, t.map k)) (← inner.mapM f g h k)
  | .withPre pre inner => return .withPre (← f pre) (← inner.mapM f g h k)

/-- `AtomicLowering.mapM`, pure. -/
def AtomicLowering.map (f : Expr → Expr) (g : LibFn → LibFn := id) (h : AtomicRMWOp → AtomicRMWOp := id)
    (k : LocalDecl → LocalDecl := id) (a : AtomicLowering) : AtomicLowering :=
  Id.run (a.mapM (m := Id) f g h k)

/-- The expression of a run-time order. -/
def AtomicOrder.exprs : AtomicOrder → Array Expr
  | .const _ => #[]
  | .runtime e => #[e]

/-- The operands of an atomic operation, in the order of its fields
(`unseq`'s before the inner operation's). -/
def AtomicLowering.operands : AtomicLowering → Array Expr
  | .native e => #[e]
  | .libCall _ args => args
  | .load _ p _ o _ => #[p] ++ o.exprs
  | .store _ p v _ o _ _ | .exchange _ p v _ o _ _ => #[p, v] ++ o.exprs
  | .compareExchange _ p e d _ s fo _ => #[p, e, d] ++ s.exprs ++ fo.exprs
  | .rmwLoop _ _ _ obj v _ o .. => #[obj, v] ++ o.exprs
  | .syncCas obj old new .. => #[obj, old, new]
  | .syncValLoop _ _ p d _ _ _ eq => #[p, d, eq]
  | .unseq ops inner => ops.map (·.1) ++ inner.operands
  | .withPre pre inner => #[pre] ++ inner.operands

/-- Whether the expansion lowering makes of an atomic operation is a
comma expression (`LowerAtomic`). -/
def AtomicLowering.isComma : AtomicLowering → Bool
  | .native (.mk (.comma ..) ..) => true
  | .native _ | .libCall .. | .compareExchange .. | .rmwLoop .. | .syncValLoop .. => false
  | .load .. | .exchange .. | .unseq .. | .withPre .. => true
  | .store _ _ _ _ _ _ value => value
  | .syncCas _ _ _ wb _ _ => wb

/-- The functions an atomic operation calls. -/
def AtomicLowering.libFns : AtomicLowering → Array LibFn
  | .native _ => #[]
  | .libCall fn _ | .load fn .. | .store fn .. | .exchange fn .. | .compareExchange fn .. => #[fn]
  | .rmwLoop l c .. | .syncValLoop l c .. => #[l, c]
  | .syncCas _ _ _ _ _ lib => (lib.map (·.1)).toArray
  | .unseq _ inner | .withPre _ inner => inner.libFns

/-- The initialiser of an object with static storage resolved: designators,
brace elision and overrides applied, each scalar the typed expression
(converted to the subobject's type) with the value typing folded it to.
Typing builds it to fold the scalars and to give a `constexpr` object its
value, and lowering resolves the tree's initialiser as written
(`StaticObjInit.init`) to it (`Init.resolveStatic`), from which it makes
the object's `Ast.GlobalInit`: the initialiser of every element and member
(`StaticInit.dense`) and the bytes (`StaticInit.flatten`). It is not part
of the tree. -/
inductive StaticInit where
  /-- Not explicitly initialised, or by empty braces. -/
  | zero
  /-- A scalar, or a whole structure or union, as written (`e`), and the
  value typing folded it to (C11 6.6), the AST's scalar
  (`Ast.StaticInit.scalar`): an arithmetic constant, or an address
  constant with the conditions on its path folded. `pointer` is the value
  of the address constant the object stores (for a pointer, an integer
  of pointer width converted from one, or a pointer converted to `_Bool`),
  `none` for an arithmetic constant. -/
  | scalar (e : Expr) (value : Ast.Expr) (pointer : Option PtrConst)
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

/-- The initialiser of an object with static storage (`Program.globalInits`),
from which lowering makes its `Ast.GlobalInit`: the initialiser as written
(`init`, with each scalar that initialises a part of the object folded,
`Init.scalar`), where typing's folding first evaluated a floating operation
whose result is free (`Ast.GlobalInit.freeFloat`), and the number of
elements of a flexible array member it gives (`Ast.GlobalInit.flexCount`). -/
structure StaticObjInit where
  init : Init
  freeFloat : Option SrcPos := none
  flexCount : Nat := 0
  deriving Repr, Inhabited, BEq

/-- Where an integer constant expression that the tree keeps as written
(`ConstExpr`) is: a place whose value the AST holds folded, in its tables,
its types or its statements. -/
inductive ConstSite where
  /-- The value of the enumerator `name` of the enumeration `enum`
  (`Ast.EnumInfo.enumerators`). -/
  | enumerator (enum : Ast.EnumId) (name : String)
  /-- The length of an array declarator of fixed length
  (`Ast.ArrayLen.fixed`), in any declarator or type name: of an object, a
  member, a parameter, a typedef, a cast or `sizeof`. -/
  | arrayBound
  /-- The width of a bit-field, of the member `member` (`none` for an
  unnamed one). -/
  | bitWidth (member : Option String)
  /-- The operand of `_Alignas` (`alignas`). -/
  | alignas
  /-- The type name of `_Alignas (type)`, which is `_Alignas (_Alignof
  (type))` (C11 6.7.5p3): the expression is that `alignofType` node, with
  the type name's span (and any size expressions of the type name, which
  are not evaluated, around it, `ExprNode.unevaluatedBounds`), and the
  value is the alignment (#508). -/
  | alignasType
  /-- The argument of GNU `__attribute__ ((aligned (e)))`. -/
  | aligned
  /-- The condition of `_Static_assert` (`static_assert`). -/
  | staticAssert
  /-- The value of a `case` label (`Stmt.case`). -/
  | caseLabel
  /-- The low end of a GNU case range, `case lo ... hi:`. -/
  | caseLow
  /-- The high end of a GNU case range. -/
  | caseHigh
  deriving Repr, Inhabited, BEq, DecidableEq

/-- An integer constant expression as written, typed (not evaluated), with
its span, beside the value typing folded it to (C11 6.6p6), which is what
the AST holds and lowering uses: the expression gives its value only, and
lowering drops it. `value` is the expression's own value, before any
conversion its place makes (a `case` label's is converted to the promoted
type of the controlling expression, `Stmt.case`). -/
structure ConstExpr where
  site : ConstSite
  expr : Expr
  value : Int
  deriving Repr, Inhabited, BEq

/-- The constant expressions `cs` in source order: by the first token of
their spans, an expression before those inside it, and otherwise in the
order typing made them (a stable sort, `ArraySort.mergeSortBy`: typing
makes them almost in source order, on which `Array.qsort` is quadratic,
#539). -/
def ConstExpr.sourceOrder (cs : Array ConstExpr) : Array ConstExpr :=
  let key (c : ConstExpr) : Span := match c.expr with | .mk _ _ _ _ sp => sp
  let lt (a b : ConstExpr) : Bool :=
    let (sa, sb) := (key a, key b)
    sa.first < sb.first || (sa.first == sb.first && sa.last > sb.last)
  ArraySort.mergeSortBy lt cs

/-- A part of a declaration or type name as written that typing reads but
the AST does not hold, not even folded (as `ConstExpr`'s): the expression
gives nothing to the program, and lowering drops it (#508). -/
inductive WrittenPart where
  /-- The size expression of a variable length array declarator of a
  parameter in a function declarator that is not a definition's (`void g
  (int n, int a[n++]);`, `sizeof (void (*)(int, int[n++]))`), typed and
  not evaluated (a prototype's bounds are `[*]`, C11 6.7.6.2p5,
  6.7.6.3p12), with the name of its hidden bound (an empty one for the
  operand of a `typeof` of variably modified type, as
  `ExprNode.typesCompatible`'s), and the parameters in scope where it is
  written, which its `local` references name: the first `count` of the
  parameters of its prototype, those declared before it, of the
  `prototypeParams` part of the same written parts whose span is `scope`,
  then those that part's `outer` gives (`void h(int n, void (*f)(int m,
  int b[n + m]));` has `m`, then `n`). The parameters are listed once per
  prototype, not once per bound: a definition with n parameters `void
  (*p)(int[n])` listed Θ(n²) of them (#546). -/
  | prototypeBound (bound : String) (size : Expr) (scope : Span) (count : Nat)
  /-- The parameters of a prototype that a `prototypeBound` part of the
  same written parts is in, or that is around such a prototype
  (`prototypeBound`'s `scope`), with the span `span` of its parameter
  declarations (from the first one's first token to the last one's last):
  `params`, those its declarations name, in order, each by its name and
  its type as adjusted (C11 6.7.6.3p7); and, for a prototype in a
  parameter declaration of another prototype, `outer`: the span of the
  other's parameter declarations (its `prototypeParams` part) and how many
  of its parameters are in scope there, those declared before (`void
  h(int n, void (*f)(int m, int b[n + m]));` has `f`'s `m`, with `h`'s
  span and 1, and `h`'s `n` and `f`). Not for a prototype inside a
  function body or a statement expression that is in another prototype:
  the parameters of a prototype around a block are not in scope there. -/
  | prototypeParams (span : Span) (params : Array (String × QualType)) (outer : Option (Span × Nat))
  /-- The argument `index` (from 0) of the GNU attribute `attr`
  (normalised: `alloc_size`, not `__alloc_size__`) that typing types as an
  expression, typed and not evaluated, and its value when it is an integer
  constant: the positions of `alloc_size` and `alloc_align` and the
  second argument of `malloc`. (The argument of `aligned` is a
  `ConstExpr`.) -/
  | attrExpr (attr : String) (index : Nat) (e : Expr) (value : Option Int)
  /-- The identifier argument `index` of the GNU attribute `attr`, as
  written (`SI`, `__SI__`), at `loc` with the span `span`: the machine mode
  of `mode`, and the function `malloc`'s first argument names (written
  `f`, `(f)`, `&f` or `*f`, the span the identifier's, #514), with the operators
  written around the name, `wrappers`, outermost first (`paren`,
  `addrOf` or `deref`, each with its span: `(&f)` has a `paren` and an
  `addrOf`). -/
  | attrName (attr : String) (index : Nat) (name : String) (wrappers : Array (String × Span))
      (loc : SrcPos) (span : Span)
  /-- The `*` of an array declarator of unspecified size, `[*]` (C11
  6.7.6.2p4, only in a prototype), at `loc` with the span `span` (the `*`
  token): the type has the array as `Ast.ArrayLen.unspecified`, but a
  parameter's own array is adjusted to a pointer (6.7.6.3p7), so that
  `void f(int a[*]);` and `void f(int a[]);` have the same type (#514). -/
  | star (loc : SrcPos) (span : Span)
  /-- A variable length array declarator as written (C11 6.7.6.2p4: one
  whose size is not an integer constant expression, or `[*]`), at `loc`
  with the span `span` (the declarator's, from its first token, or its
  `[` in an abstract declarator, to its `]`: `a[n]`, `(*p)[n]`, `[n]` in
  `sizeof (int [n])`, each of `a[n][m]` and `a[n]`), in any declarator
  or type name (#530): the type has it as an array of variable length
  (`Ast.ArrayLen.variable`, with `bound`, the id or the name of its
  bound) or of unspecified size (`[*]`, `bound` none), and a parameter's
  own array is adjusted to a pointer (6.7.6.3p7), so that the tree's
  types do not keep the declarator, nor its span. -/
  | vlaDeclarator (bound : Option String) (loc : SrcPos) (span : Span)
  /-- The type specifier `typeof (type-name)` or `typeof_unqual
  (type-name)` (C23 6.7.2.5; GCC's `__typeof__`), `unqual` for
  `typeof_unqual`, at `loc` with the span `span` (the specifier, from the
  keyword to the closing parenthesis): `type`, its operand as written,
  with the typedef names written (`QualType.written`), which the
  specifier's type does not keep when it removes the qualifiers
  (`typeof_unqual (I)` is `int` for `typedef const int I;`, #514). -/
  | typeofType (unqual : Bool) (type : QualType) (loc : SrcPos) (span : Span)
  /-- A string literal that typing reads as text, not as an object, as
  written, its text `value` (each code unit or code point a character),
  at `loc` with the span `span` (the literal's tokens): the argument
  `index` of the attribute `owner` (normalised: `section`, `alias`,
  `visibility`, `tls_model`, `deprecated`, `nodiscard`), or the message
  of `_Static_assert` (owner `_Static_assert`, index 1) (#514), or the
  assembler name of a declarator (owner `asm`, index 0: `int x asm
  ("y");`, which the symbol or the explicit register variable's register
  holds as its value only, #524). -/
  | text (owner : String) (index : Nat) (value : String) (loc : SrcPos) (span : Span)
  /-- A size expression of a variable length array declarator, typed, that
  the tree holds nowhere else, with the name of its bound (#514): one in
  the type name of a compound literal that GCC takes as its object's
  initialiser list (`int (*p)[n] = (int (*)[n++]){ a };`,
  `Init.compound`), not evaluated (nothing evaluates it, as GCC does not),
  its bound a hidden bound (an empty name for the operand of a `typeof` of
  variably modified type, as `prototypeBound`'s); or one that reads a
  bound (a `__vla_bound` object of the `--emit=c` output, or a hidden
  bound), whose array has that bound (`Ast.ArrayLen.variable`). -/
  | boundSize (bound : String) (size : Expr)
  /-- The assignment as written that sets the hidden bound `bound` from a
  `__vla_bound` object of the `--emit=c` output (`Stmt.vlaBound`, whose
  size is the operand assigned): at `loc` with the span `span` (the whole
  expression), the constructs written for it, outermost first, each with
  its span: `paren` around the assignment, `assign`, then `paren` around
  the object's name and the name, `var` (#514). -/
  | boundAssign (bound : String) (written : Array (String × Span)) (loc : SrcPos) (span : Span)
  /-- The type name as written (`type`, with its typedef names and
  qualifiers) of the expression at `loc` with the span `span`, whose node
  holds it otherwise: `va_arg`'s, whose node has the type unqualified, as
  the AST has it; or the type a typedef declaration gives the name declared
  at `loc` (its identifier's position; `span` is the init-declarator's),
  as written, which the name's type in `Program.typedefs` has with the
  name as its spelling (`typedef A B;` has `B`'s type spelled `B`, not
  `A`), and which a redefinition does not change (#514), with the name
  declared (`name`: none for a type name, #524). -/
  | typeName (name : Option String) (type : QualType) (loc : SrcPos) (span : Span)
  /-- The parentheses written around a construct the tree keeps without
  them, which only group it: a compound literal that GCC takes as its
  object's initialiser list (`Init.compound`, `T s = ((T){ 1 });`), and a
  string argument of an attribute (`section ((".s"))`, `text`), and a
  parenthesised declarator (`int (c)[2];`, `int (*)(void)` in a type
  name, in every declarator: the type does not keep them, #524): the span
  of each pair, outermost first (#514). -/
  | parens (spans : Array Span)
  /-- The type `_Atomic` makes atomic, as written (`type`, with its typedef
  names and qualifiers, `QualType.written`), which the atomic type does not
  keep: its base (`Ast.CType.atomic`) is an unqualified `CType`, without
  the typedef name it was written with (`_Atomic (T)` and `_Atomic T`
  with `typedef int T;` have the type `_Atomic int`, #518). At `loc` with
  the span `span`: the operand of the specifier `_Atomic ( type-name )`
  (the span the specifier's, from the keyword to the closing parenthesis),
  or, for the qualifier `_Atomic` among declaration specifiers, the type
  the other specifiers give, before their qualifiers (for `__auto_type`,
  the type inferred from the initialiser), the span the qualifier's (the
  last, when there are several). Not for `_Atomic` in a pointer
  declarator or in the brackets of a parameter's array declarator, whose
  base is a pointer type the declarator forms, without a typedef name. -/
  | atomicBase (type : QualType) (loc : SrcPos) (span : Span)
  /-- The type that `mode` attributes replace, as written (`type`, with its
  typedef names and qualifiers), which the type they give does not keep
  (`T x __attribute__ ((mode (QI)));` with `typedef int T;` has the type
  `signed char`, #518): the type they apply to, before the first of them,
  when together they change it (none when they give the type they apply
  to, which keeps its typedef name). At `loc` with the span `span`: the
  last attribute's (its name's), in the order GCC applies them
  (`Elab.declModes`). -/
  | modeBase (type : QualType) (loc : SrcPos) (span : Span)
  /-- The sole parameter of type `void` of a parameter list (`(void)`,
  C11 6.7.6.3p10, or written with a typedef name of `void`, `(V)` with
  `typedef void V;`), as written (`type`): the function type has no
  parameters, and so does not keep the parameter, nor the name (#518),
  nor what tells `(void)` from C23's `()` (C23 6.7.7.4p13: both declare
  no parameters, #527). At `loc` with the span `span`: the parameter
  declaration's. -/
  | voidParam (type : QualType) (loc : SrcPos) (span : Span)
  /-- The type one declaration of an object or a function declares, as
  written (`type`, with its typedef names at every depth,
  `QualType.written`), at `loc` with the span `span` (its identifier's):
  kept when that type has a typedef name below the outermost ones its
  `Ast.DeclLoc.spelling` records (a parameter's `int (*)(T)`, an object's
  `T *`), for the type of an entity declared more than once is composed
  from its declarations, and has the names of one of them only (`void f
  (int (*)(T)); void f (int (*)(U));` has the type of the first, #524).
  Not for a declaration through a typedef name of function type (`F f;`),
  whose names are the typedef's. Kept whatever its typedef names (with
  the typedef name of `F f;` as its `written`) for a declaration in the
  argument of an `assume` attribute, which the entity does not get (its
  `Ast.DeclLoc` is not kept, #520): the tree has it there only. -/
  | declaredType (type : QualType) (loc : SrcPos) (span : Span)
  /-- A parameter declaration of a parameter type list, as written, at
  `loc` with the span `span` (the declaration's, from its specifiers to
  its attributes): the identifier it declares (`name`, none for an
  abstract declarator) and the type its declarator gives, before `mode`
  attributes and the adjustment (`type`: C11 6.7.6.3p7–8 adjust an array
  or a function to a pointer, so that the function type has `int *` for
  both `int a[]` and `int *a`), with `static` in the brackets of its
  outermost array declarator (`isStatic`, `int a[static 4]`); and its
  type after them, with its qualifiers (`adjusted`: those of the
  declaration, and those in an array declarator's brackets, `int a[const
  2]`), which the function type has without them (C11 6.7.6.3p15:
  `void f (const int);` is `void f (int);`). Kept for every parameter
  declaration of every parameter type list but a sole `void` parameter
  (`(void)`, and `(V)`, `voidParam`): of a declaration, a definition, a
  nested declarator, a type name (#524). -/
  | param (name : Option String) (type adjusted : QualType) (isStatic : Bool) (loc : SrcPos) (span : Span)
  deriving Repr, Inhabited, BEq

/-- The span of a written part (`WrittenPart`): its expression's, or its
name's. -/
def WrittenPart.span : WrittenPart → Span
  | .prototypeBound _ (.mk _ _ _ _ sp) _ _ | .attrExpr _ _ (.mk _ _ _ _ sp) _ | .attrName _ _ _ _ _ sp
  | .prototypeParams sp _ _
  | .boundSize _ (.mk _ _ _ _ sp)
  | .star _ sp | .vlaDeclarator _ _ sp | .typeofType _ _ _ sp | .text _ _ _ _ sp | .boundAssign _ _ _ sp | .typeName _ _ _ sp
  | .atomicBase _ _ sp | .modeBase _ _ sp | .voidParam _ _ sp | .declaredType _ _ sp | .param _ _ _ _ _ sp => sp
  | .parens sps => sps[0]?.getD default

/-- `f` applied to the expression of a written part (`WrittenPart`), and
`t` to its types (those of a prototype's parameters, `prototypeParams`). -/
def WrittenPart.mapExpr (f : Expr → Expr) (t : QualType → QualType := id) : WrittenPart → WrittenPart
  | .prototypeBound b x sc n => .prototypeBound b (f x) sc n
  | .prototypeParams sp ps o => .prototypeParams sp (ps.map fun (n, q) => (n, t q)) o
  | .attrExpr a i e v => .attrExpr a i (f e) v
  | .boundSize b x => .boundSize b (f x)
  | p@(.attrName ..) | p@(.star ..) | p@(.vlaDeclarator ..) | p@(.text ..) | p@(.boundAssign ..) | p@(.parens ..) => p
  | .typeName n q l sp => .typeName n (t q) l sp
  | .typeofType u q l sp => .typeofType u (t q) l sp
  | .atomicBase q l sp => .atomicBase (t q) l sp
  | .modeBase q l sp => .modeBase (t q) l sp
  | .voidParam q l sp => .voidParam (t q) l sp
  | .declaredType q l sp => .declaredType (t q) l sp
  | .param n q a st l sp => .param n (t q) (t a) st l sp

/-- The written parts `ps` in source order, as `ConstExpr.sourceOrder`. -/
def WrittenPart.sourceOrder (ps : Array WrittenPart) : Array WrittenPart :=
  let lt (a b : WrittenPart) : Bool :=
    let (sa, sb) := (a.span, b.span)
    sa.first < sb.first || (sa.first == sb.first && sa.last > sb.last)
  ArraySort.mergeSortBy lt ps

/-- As `Ast.FunctionBody`, with a typed body, whose declarations
(`LocalDecl`) give the automatic objects (`Ast.FunctionBody.locals`). -/
structure FunctionBody where
  params : Array Ast.Param
  knr : Bool := false
  body : Stmt
  /-- The automatic objects whose address the source takes, by name, in
  the order they were made: lowering marks each
  (`LocalVar.notRegisterable`), which its declaration does not. -/
  addressTaken : Array String := #[]
  /-- The operands of `typeof` written in the definition's body (its
  declarations and type names, an old-style definition's parameter
  declarations too) that are not evaluated, typed, in source order. They
  give their types only, and lowering drops them. (A variably modified
  operand that is evaluated is the statement `typeofOperand`.) -/
  typeofOperands : Array Expr := #[]
  /-- The integer constant expressions written in the definition's body
  (as `typeofOperands`) whose values the AST holds folded (`ConstExpr`),
  in source order (`ConstExpr.sourceOrder`). Lowering drops them. -/
  constExprs : Array ConstExpr := #[]
  /-- The parts of the declarations and type names written in the
  definition's body (as `typeofOperands`) that the AST does not hold
  (`WrittenPart`), in source order (`WrittenPart.sourceOrder`). Lowering
  drops them. -/
  writtenParts : Array WrittenPart := #[]
  /-- The position of the definition's first token (its declaration
  specifiers): that of the `return 0` that lowering ends `main`'s body
  with (C11 5.1.2.2.3, `FunctionBody.toAst`). -/
  start : SrcPos := default
  /-- The return type as the definition declares it, which may differ from
  the function's (`FunctionDecl.type`, composed with the other
  declarations: `enum E main(void) {}` after `int main(void);`): the body
  of `main` ends with `return 0` when it is `int` (`FunctionBody.toAst`). -/
  ret : QualType := default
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
  /-- As `Ast.FunctionDecl.typeQuals`. -/
  typeQuals : Ast.Quals := {}
  deriving Repr, Inhabited, BEq

/-- The first id of a composite or enumeration of the source-only storage
(`SourceOnly`): `sourceIdBase + i` is its entry `i`. -/
def sourceIdBase : Nat := 2 ^ 32

/-- What typing made while typing the expressions that are checked but not
evaluated and that typing does not keep (`Elab.typedOnly`: the payload
string of `__builtin_nan`; and the string literals and objects with
static storage of a generic selection's other associations and of the
operand of `__builtin_constant_p`, `Elab.State.discarding`), which are not part of the program: lowering never
reads them, and the elaborated AST does not have them. The tree keeps them
so that those expressions, kept as written, refer to entries that exist:
the composites and enumerations (whose ids are from `sourceIdBase` on),
the string literals, the objects with static storage (with their
initialisers) and functions they declared, and their automatic objects.
Their generated names are typing's own (`base.sN`), so none is the name of
a part of the program. -/
structure SourceOnly where
  composites : Array Ast.Composite := #[]
  enums : Array Ast.EnumInfo := #[]
  strings : Array Ast.StringData := #[]
  globals : Array Ast.GlobalVar := #[]
  /-- The typed initialiser of each object of `globals`, in order. -/
  globalInits : Array (Option StaticObjInit) := #[]
  functions : Array FunctionDecl := #[]
  locals : Array LocalVar := #[]
  deriving Inhabited, BEq

/-- Whether `so` holds nothing. -/
def SourceOnly.isEmpty (so : SourceOnly) : Bool :=
  so.composites.isEmpty && so.enums.isEmpty && so.strings.isEmpty && so.globals.isEmpty &&
    so.functions.isEmpty && so.locals.isEmpty

/-- A typed translation unit: what `Ast.Program` has, with typed function
bodies, and the target itself rather than its name, for the layout facts
lowering and its readers need (sizes, alignments, lock-free sizes).
Objects with static storage have no `Ast.GlobalInit`: their
initialisers are `globalInits`, typed as written with the values typing
folded (typing evaluates constant expressions), from which lowering makes
them. -/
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
  for an object without one, which has no `Ast.GlobalInit`). -/
  globalInits : Array (Option StaticObjInit) := #[]
  /-- The typed initialiser of each object of `sharedGlobals`, in order. -/
  sharedGlobalInits : Array (Option StaticObjInit) := #[]
  /-- Whether some atomic structure or union type was formed while its
  base was incomplete: its layout is recorded as size and alignment 0, and
  lowering gives every such type its final layout (`Link.fixAtomics`). -/
  earlyAtomics : Bool := false
  /-- What typing made for expressions checked but not evaluated
  (`SourceOnly`). -/
  sourceOnly : SourceOnly := {}
  /-- The operands of `typeof` written outside function bodies (at file
  scope, in members, in parameter lists) that are not evaluated, typed, in
  source order (as `FunctionBody.typeofOperands`). -/
  typeofOperands : Array Expr := #[]
  /-- The integer constant expressions written outside function bodies
  whose values the AST holds folded (`ConstExpr`), in source order (as
  `FunctionBody.constExprs`). -/
  constExprs : Array ConstExpr := #[]
  /-- The parts of the declarations and type names written outside
  function bodies that the AST does not hold (`WrittenPart`), in source
  order (as `FunctionBody.writtenParts`). -/
  writtenParts : Array WrittenPart := #[]
  /-- The definitions with `gnu_inline` (GCC uses one only for inlining)
  that a later definition of the same function replaced, as they were
  when it did, with their bodies as written, in source order (#514). They
  are not part of the program: lowering never reads them. -/
  replacedFunctions : Array FunctionDecl := #[]
  /-- The external symbols the unit uses (`Ast.Program.usedExternals`),
  which lowering copies. -/
  usedExternals : Array String := #[]
  /-- The order of the translation unit's positions (`Ast.Program.sections`). -/
  sections : Array (String × Nat) := #[]
  deriving Inhabited

end LeanCFrontend.TypedSource
