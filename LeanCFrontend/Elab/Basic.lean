/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import Std.Data.HashMap
import Std.Data.HashSet
import Std.Data.TreeMap
import LeanCFrontend.Ast.Program
import LeanCFrontend.Ast.TypeIntern
import LeanCFrontend.Ast.TypeMemo
import LeanCFrontend.Options
import LeanCFrontend.Syntax.Cst
import LeanCFrontend.TypedSource.ToAst
import LeanCFrontend.TypedSource.Traverse
import LeanCFrontend.TypedSource.MapIds
import LeanCFrontend.TypedSource.StaticData
import LeanCFrontend.Elab.BuiltinRivals
import LeanCFrontend.Elab.BuiltinTypes

/-!
# The elaboration monad

The elaborator's state: the target and dialect, the composite and enum
tables, the scope stack for ordinary identifiers and tags, the globals and
functions declared so far, and the diagnostics. Errors are reported into
the state and then thrown; declarations and statements catch them, which is
how elaboration recovers. Because `EStateM` keeps its state when an
exception is thrown, scopes and tables stay consistent after recovery.
-/

namespace LeanCFrontend.Elab

open Ast

/-- What an ordinary identifier denotes in a scope. -/
inductive OrdBinding where
  | typedef (t : QualType)
  /-- An enumeration constant, with its value and type. -/
  | enumConst (value : Int) (ty : QualType)
  /-- A local object, by unique name. -/
  | local (name : String) (ty : QualType)
  /-- An object with linkage or static storage: index into `State.globals`. -/
  | global (idx : Nat)
  /-- A function: index into `State.functions`. -/
  | function (idx : Nat)
  deriving Repr, Inhabited, BEq

/-- What owns an assembler-level symbol. -/
inductive SymOwner where
  /-- An object: index into `State.globals`. -/
  | global (idx : Nat)
  /-- A function: index into `State.functions`. -/
  | function (idx : Nat)
  /-- A string literal's object. -/
  | string
  deriving Repr, Inhabited, BEq

inductive TagBinding where
  | composite (id : CompositeId)
  | enum (id : EnumId)
  deriving Repr, Inhabited, BEq

inductive ScopeKind where
  | file
  | block
  /-- A function prototype scope (C11 6.2.1p4). -/
  | prototype
  deriving Repr, Inhabited, BEq

/-- An open scope. The bindings themselves live in `State.ordinary` and
`State.tags`; the scope records which names it binds, so that closing it
can remove them. -/
structure Scope where
  kind : ScopeKind
  ordinaryNames : Array String := #[]
  tagNames : Array String := #[]
  /-- How many structure, union and enumerated types were declared in this
  scope (`newComposite`, `newEnum`), with a tag or not. -/
  typesDeclared : Nat := 0
  /-- 1 + the index of the last token of the innermost block that this
  scope is in or is (C11 6.8.2p2, 6.8.5p5: a compound statement, function
  bodies and the bodies of statement expressions included, or a `for`
  statement), where the scope of a block-scope declaration in it ends
  (`withScope`, `Ast.DeclLoc.scopeEnd`); 0 outside every block. A scope
  opened without one is in the enclosing scope's block. The other blocks
  (6.8.4p3, 6.8.5p5: the other selection and iteration statements, and
  the sub-statements of all of them) need none: a declaration in one is
  in a compound statement or a `for` statement inside it, or is the first
  clause of the `for` statement itself. A function definition's scope is
  its body's block, from its parameters on (6.2.1p4). -/
  blockLast : Nat := 0
  /-- The declarations with linkage this scope binds, each with its type
  here: the composite with the visible prior declaration's type, if there
  is one with linkage, and else its own (C11 6.2.7p4; #363, #369). A
  block-scope `extern` declaration completes or prototypes the entity for
  its block only. -/
  linkedTypes : Std.HashMap String (OrdBinding × QualType) := {}
  /-- For each function declaration this scope binds (`linkedTypes`), the
  alignment GCC gives the value of a call of it (`__alignof__ (f ())`),
  which the function type does not keep (its result type is
  unqualified): that of the visible prior declaration with linkage, if
  there is one, as GCC keeps the first declaration's result type, and
  else of its own result type (0 for the type's own alignment). `none`
  when it is not known, for a declaration through a typedef name of
  function type or `typeof` (`F f;`), whose result's alignment
  `State.alignedResults` gives (#548). -/
  resultAligns : Std.HashMap String (Option Nat) := {}
  deriving Inhabited

/-- For each name, its bindings from the innermost scope outwards, each with
the depth (an index into `State.scopes`) of the scope that made it. A lookup
takes constant time however deeply scopes nest. -/
abbrev ScopedMap (β : Type) := Std.HashMap String (List (Nat × β))

namespace ScopedMap

def find? (m : ScopedMap β) (name : String) : Option β :=
  -- (`getD`, not `get?`: no option is made for the list, ledger 72.)
  match m.getD name [] with
  | (_, b) :: _ => some b
  | [] => none

/-- The innermost binding of `name`, with the depth of the scope that
made it. -/
def findDepth? (m : ScopedMap β) (name : String) : Option (Nat × β) :=
  (m.getD name []).head?

/-- The binding made by the scope at `depth`, if any. Only the bindings of
deeper scopes are passed over, so this takes constant time for the innermost
scope. -/
def findAt? (m : ScopedMap β) (depth : Nat) (name : String) : Option β :=
  match (m.getD name []).dropWhile (·.1 > depth) with
  | (d, b) :: _ => if d == depth then some b else none
  | [] => none

/-- Bind `name` in the scope at `depth`, replacing that scope's binding if
it has one. Returns whether it had none. Takes constant time when `depth` is
at least as deep as every binding of `name`. -/
def bind (m : ScopedMap β) (depth : Nat) (name : String) (b : β) : ScopedMap β × Bool :=
  let l := m.getD name []
  let (inner, outer) := l.span (·.1 > depth)
  match outer with
  | (d, _) :: rest =>
    if d == depth then (m.insert name (inner ++ (depth, b) :: rest), false)
    else (m.insert name (inner ++ (depth, b) :: outer), true)
  | [] => (m.insert name (inner ++ [(depth, b)]), true)

/-- Remove the binding of `name` made by the scope at `depth`. -/
def unbind (m : ScopedMap β) (depth : Nat) (name : String) : ScopedMap β :=
  let (inner, outer) := (m.getD name []).span (·.1 > depth)
  let outer := match outer with
    | (d, _) :: rest => if d == depth then rest else outer
    | [] => []
  match inner ++ outer with
  | [] => m.erase name
  | l => m.insert name l

end ScopedMap

/-- The `switch` statement being elaborated. -/
structure SwitchCtx where
  /-- The promoted type of the controlling expression. -/
  kind : IntKind
  /-- The case values seen so far, as inclusive ranges `lo ↦ hi` (a single
  value is `v ↦ v`), ordered so that a new label is checked in logarithmic
  time. -/
  cases : Std.TreeMap Int Int := {}
  hasDefault : Bool := false
  /-- The statement expressions enclosing the `switch`, innermost first. -/
  stmtExprs : List Nat := []
  /-- `FnCtx.vmLive` at the `switch`: its labels may not be in the scope of
  more variably modified declarations (C11 6.8.4.2p2). -/
  live : List (String × Bool) := []
  deriving Inhabited

/-- The parts of `FnCtx` about the function itself. -/
structure FnSig where
  name : String
  ret : QualType
  variadic : Bool
  /-- Whether the function is an inline definition with external linkage
  that may be an inline definition only (`extern inline` with
  `gnu_inline`, or a C99 `inline` definition), where
  `__builtin_va_arg_pack` and `__builtin_va_arg_pack_len` may be used; at
  the end of the translation unit (`vaArgPackUses`) it must be one. -/
  inlineDef : Bool := false
  /-- The unique name of the last named parameter, for `va_start`. -/
  lastParam : Option String := none
  /-- The outermost parameter bounds the body sets under the `--emit=c`
  naming convention, `__vla_bound_paramK` (`_static`): the parameter's
  index, `static`, and the bound (`Ast.Param.outerBound`; linked on
  entry when the body's entry sets them). -/
  outerLinks : Array (Nat × Bool × String) := #[]
  /-- The symbol of the function's `__func__` array, once referred to. -/
  funcName : Option String := none
  /-- The function's index among the translation unit's functions: its
  symbol is `linkKey true index` until the symbols are settled, for the
  label addresses (`&&label`) it takes. -/
  index : Nat := 0
  deriving Inhabited

/-- The parts of `FnCtx` about the function's automatic objects and blocks. -/
structure FnLocals where
  /-- Every automatic object of the function other than its parameters. -/
  locals : Array LocalVar := #[]
  /-- Unique names already given to the function's objects. -/
  usedNames : Std.HashSet String := {}
  /-- Objects declared `register`, whose address may not be taken. -/
  registers : Std.HashSet String := {}
  /-- The explicit register variables (`LocalVar.asmRegister`), with their
  registers. -/
  asmRegs : Std.HashMap String String := {}
  /-- For each enclosing block, innermost last, the objects whose lifetime
  it bounds, by their declarations (`TypedSource.LocalDecl`). -/
  blocks : Array (Array TypedSource.LocalDecl) := #[]
  /-- The numbers of the enclosing blocks (`TypedSource.Stmt.block`), as
  `blocks`, and the next block's. -/
  scopeIds : Array Nat := #[]
  nextScope : Nat := 1
  /-- By object (`locals`): the number of the block whose list has it, 0
  for none (a variable length array object). -/
  owners : Array Nat := #[]
  /-- The declarations of the objects made in code typing dropped
  (`declareDropped`), by the number of the block that declares them at its
  end, 0 for the body's end (those whose own scope is dropped too); and
  their indices (`TypedSource.LocalDecl.index`). -/
  dropped : Std.HashMap Nat (Array TypedSource.LocalDecl) := {}
  droppedIdx : Std.HashSet Nat := {}
  /-- The block-scope static objects of variably modified type, by global
  index: their declared types. The global's own type has the variable
  length arrays incomplete (`staticVMType?`); a reference to the object is
  to its declared type, `*(T *)&g`. -/
  staticViews : Std.HashMap Nat QualType := {}
  deriving Inhabited

/-- The parts of `FnCtx` about labels, jumps and statement expressions. -/
structure FnJumps where
  /-- Labels defined so far. -/
  labels : Std.HashMap String SrcPos := {}
  /-- `goto` targets, checked at the end of the body. -/
  gotos : Array (String × SrcPos) := #[]
  /-- The statement expressions open at this point, innermost first, and
  the number opened so far: a jump may leave a statement expression but
  not enter one (GCC manual, "Statement Exprs"). -/
  stmtExprs : List Nat := []
  nextStmtExpr : Nat := 0
  /-- The statement expressions enclosing each label and each `goto` (in
  the order of `gotos`). -/
  labelStmtExprs : Std.HashMap String (List Nat) := {}
  gotoStmtExprs : Array (List Nat) := #[]
  /-- The positions of the `case` and `default` labels, in order. -/
  caseLabels : Array SrcPos := #[]
  /-- `vmLive` at each label, and at each `goto` (in the order of
  `gotos`). -/
  labelLives : Std.HashMap String (List (String × Bool)) := {}
  gotoLives : Array (List (String × Bool)) := #[]
  /-- The labels whose address (`&&label`) the body takes, with where:
  checked at the end of the body. -/
  labelAddrs : Array (String × SrcPos) := #[]
  /-- The computed `goto`s (`goto *e`) of the body. -/
  computedGotos : Array SrcPos := #[]
  deriving Inhabited

/-- The parts of `FnCtx` about the statements being elaborated: loops,
`switch` statements, initialisers and constants. -/
structure FnFlow where
  /-- Whether an initialiser list is being typed (`Elab.initList`), and
  whether one of its initialisers replaced another. -/
  initDepth : Nat := 0
  initGone : Bool := false
  loopDepth : Nat := 0
  breakDepth : Nat := 0
  switches : Array SwitchCtx := #[]
  /-- The values of this function's automatic `constexpr` objects, by
  unique name (C23 6.7.1). -/
  constants : Std.HashMap String StaticInit := {}
  /-- Of those whose folding evaluated an operation with a free floating
  result (`GlobalInit.freeFloat`), the initialisers of their scalar
  subobjects, by member path: a read of one is that initialiser, left for
  the run, which reports it (docs/INTERP.md, *Free floating results*), as
  a jump past the declaration would otherwise hide it; a read of another
  subobject reads the object. -/
  freeConstants : Std.HashMap String (Array (List Nat × TypedSource.Expr)) := {}
  /-- The temporaries holding the shared value of a GNU range initialiser,
  with the expression each holds and its declaration (`Elab/Body.lean`,
  `shareRangeValue`). -/
  rangeTemps : Std.HashMap String (TypedSource.Expr × TypedSource.LocalDecl) := {}
  deriving Inhabited

/-- The function definition whose body is being elaborated. Its fields are in
parent structures, so that each change copies few fields (as `State`'s). -/
structure FnCtx extends FnSig, FnLocals, FnJumps, FnFlow where
  /-- The variably modified declarations whose scope the current point is
  in, innermost first: the hidden bounds (`false`) and the variable length
  array objects (`true`), as `docs/AST.md` (*Variably modified types*)
  defines the scope of each, for the jump rules (C11 6.8.6.1p1, 6.8.4.2p2;
  lowering frees the arrays a jump leaves). -/
  vmLive : List (String × Bool) := []
  /-- Whether the body has a variably modified declaration (`pushLive`):
  a computed `goto` is then refused (`docs/AST.md`, *Labels as values*). -/
  hasVM : Bool := false
  deriving Inhabited

/-- What the declarations of a function seen so far say, beyond its
`FunctionDecl`. -/
structure FunAux where
  /-- Whether some file-scope declaration has `extern` or lacks `inline`
  (C11 6.7.4p7). -/
  externOrNonInline : Bool := false
  /-- Whether it is defined (an alias counts as a definition). -/
  defined : Bool := false
  /-- For a definition with `gnu_inline`, whether that definition is
  external. -/
  gnuDef : Option Bool := none
  /-- Whether the `inline` declarations have `gnu_inline`, from the first
  one; GCC requires them to agree. -/
  gnuInline : Option Bool := none
  /-- Whether some declaration gave it an assembler name, even one equal to
  its C name. -/
  asmLabeled : Bool := false
  /-- Of GNU `noreturn` and the attributes that conflict with it, the
  first that applied to it, over its declarations so far: `some none`
  for `noreturn`, `some (some NAME)` for the conflicting `NAME`. GCC
  ignores the others (`Elab/Declare.lean`, `resolveNoreturn`). -/
  noreturnFirst : Option (Option String) := none
  /-- Whether that first is the attribute of GCC's built-in function of
  the name (`builtinRival?`), which applies before any declaration's. -/
  builtinRival : Bool := false
  /-- The attribute of GCC's built-in function of the name, when its first
  declaration has a type that GCC's matching with the built-in's may or
  may not accept (`Elab.builtinFirst`, `BuiltinKeep.unknown`): whether
  GCC then keeps the built-in's attributes depends on rules of its own
  for such types, which are not modelled, so a later GNU `noreturn` is
  not supported. -/
  builtinUnknown : Option String := none
  deriving Inhabited

/-- `builtinRivalTable` by name. -/
def builtinRivalMap : Std.HashMap String (String × String × Option Standard) :=
  builtinRivalTable.foldl (fun m (n, a, t, d) => m.insert n (a, t, d)) {}

/-- The attribute conflicting with GNU `noreturn` that GCC 14's built-in
function `name` has in dialect `d`, and the built-in's type as GCC spells
it (`builtinRivalTable`). -/
def builtinRival? (d : Dialect) (name : String) : Option (String × String) :=
  match builtinRivalMap[name]? with
  | some (a, t, iso) =>
    if d.gnu || iso.any (fun s => compare s d.std != .gt) then some (a, t) else none
  | none => none

/-- `builtinTypeTable` by name. -/
def builtinTypeMap : Std.HashMap String (String × Option Standard × Bool) :=
  builtinTypeTable.foldl (fun m (n, t, d, k) => m.insert n (t, d, k)) {}

/-- The type, as GCC spells it, of GCC 14's built-in library function
`name` in dialect `d`, and whether an old-style definition of it keeps its
parameters for the later declarations (`builtinTypeTable`). -/
def builtinType? (d : Dialect) (name : String) : Option (String × Bool) :=
  match builtinTypeMap[name]? with
  | some (t, iso, k) =>
    if d.gnu || iso.any (fun s => compare s d.std != .gt) then some (t, k) else none
  | none => none

/-- The record of a function `name` that the frontend declares itself, as
GCC's built-in function of the name, when that has an attribute
conflicting with GNU `noreturn` (`builtinRival?`): an implicit declaration
(`-fpermissive`), or the declaration of a library function that a builtin
calls (`externFunction`). GCC keeps the built-in's attributes then. -/
def builtinFunAux? (d : Dialect) (name : String) : Option FunAux :=
  (builtinRival? d name).map fun (r, _) => { noreturnFirst := some (some r), builtinRival := true }

/-- Whether `n` is spelt as a built-in function (#477): in the namespaces
of GCC 14's built-in functions (`__builtin_`, `__sync_`, `__atomic_`), or
one of Clang's builtins the frontend accepts (`__c11_atomic_`, and the
elementwise ones with `--elementwise-builtins`, which are otherwise
ordinary names, as for GCC). A program's function of such a name with
external linkage is not supported (`unsupported.builtin-redeclaration`):
GCC 14 calls the built-in or the declared function depending on the
declaration's type, on the arguments and on the optimisation level
(black-box tests). -/
def builtinSpelling (opts : Options) (n : String) : Bool :=
  if n.startsWith "__builtin_elementwise_" then
    opts.elementwiseBuiltins && (Ast.MinMaxOp.ofBuiltinName? n).isSome
  else n.startsWith "__builtin_" || n.startsWith "__sync_" || n.startsWith "__atomic_" ||
    n.startsWith "__c11_atomic_"

/-- The parameters of a prototype (C11 6.2.1p4, function prototype scope)
being elaborated, for `LocalVar.notRegisterable`: the names of those
declared so far, which a later parameter's declarator may refer to (by
their C names, `Elab/Types.lean`, `funParams`), those declared `register`,
and those whose address the declarators take. And, for the bounds as
written that typing keeps (`TypedSource.WrittenPart.prototypeBound`), the
prototype's record of its parameters (`TypedSource.WrittenPart.prototypeParams`):
the span of its parameter declarations (`span`), the parameters bound so
far (`locals`, by name and adjusted type), the prototype it is in and how
many of that one's parameters are in scope (`outer`), and whether a bound
kept refers to it (`used`), so that it is kept when the prototype ends
(#546). -/
structure ProtoParams where
  declared : Std.HashSet String := {}
  registers : Std.HashSet String := {}
  addrTaken : Std.HashSet String := {}
  span : TypedSource.Span := {}
  locals : Array (String × QualType) := #[]
  outer : Option (TypedSource.Span × Nat) := none
  used : Bool := false
  deriving Inhabited

/-- The prototypes being elaborated `old`, as a rollback restores them,
with the record of the innermost one's parameters marked used if it is in
`new` (`ProtoParams.used`): a bound kept since refers to it. (Only the
innermost can be marked by code typed within it, which opens and closes
its own prototypes: a prototype is marked by its own bounds and when one
inside it ends. So the others are reused as they are, in constant time:
the Codex review of #546.) -/
def ProtoParams.keepUsed : List ProtoParams → List ProtoParams → List ProtoParams
  | o :: os, n :: _ => if n.used && !o.used then { o with used := true } :: os else o :: os
  | os, _ => os

/-- A declaration's provenance (`Ast.DeclProvenance`) from the token of its
identifier, given the digests of the physical files computed so far, by
source of bytes, with those it computed added (`Frontend.tokenProvenance`). -/
abbrev ProvenanceOf :=
  Std.HashMap Nat (Option String) → Syntax.Token → Ast.DeclProvenance × Std.HashMap Nat (Option String)

/-- What typing reads besides the syntax tree to give each declaration of
an object or function its scope and provenance (`Ast.DeclLoc.scopeStart`,
`scopeEnd`, `provenance`) where it declares it (`declaredAt`): the token
stream that the tree's locations index (`Syntax.Loc.first` and `last`,
`Syntax.parseFull`), and, when the provenance is wanted, how to find it
from a token. A tree typed without its tokens (the default) gives its
declarations neither. -/
structure DeclSource where
  tokens : Array Syntax.Token := #[]
  provenance? : Option ProvenanceOf := none
  deriving Inhabited

/-- What typing keeps to give the declarations their scopes and provenance
(`declaredAt`), one field of the state so that the state stays small (the
block a declaration is in is its scope's, `Scope.blockLast`). -/
structure DeclScopes where
  /-- The tokens and provenance they come from (`DeclSource`). -/
  source : DeclSource := {}
  /-- The digests of the physical files computed so far for the
  declarations' provenance (`ProvenanceOf`), by source of bytes: each
  source is hashed once. Kept by the rollbacks that keep diagnostics. -/
  digests : Std.HashMap Nat (Option String) := {}
  deriving Inhabited

/-- An entity declared `deprecated` (#473): GNU `__attribute__((deprecated))`
or `deprecated(MSG)`, C23 `[[deprecated]]` or `[[deprecated(MSG)]]`. -/
structure DeprecatedInfo where
  /-- Its name, as the warning gives it; empty for a structure, union or
  enumeration without a tag ("type is deprecated"). -/
  name : String
  /-- The message of the last `deprecated` attribute that had one (GCC 14
  keeps it when a later one has none). -/
  msg : Option String := none
  /-- Its latest declaration, which the note "declared here" shows; none for
  a typedef name, as GCC gives none. -/
  declared : Option SrcPos := none
  deriving Inhabited

/-- `old`, declared deprecated again (or redeclared, `msg` none) by a later
declaration: the latest message, and the latest declaration. -/
def DeprecatedInfo.update (old : Option DeprecatedInfo) (new : DeprecatedInfo) : DeprecatedInfo :=
  match old with
  | some o => { new with msg := new.msg <|> o.msg }
  | none => new

/-- The deprecated entities (`DeprecatedInfo`), by what identifies each:
objects with linkage or static storage and functions by index (so the
declarations of one entity share it, in any scope), automatic objects by
unique name, typedef names and enumeration constants by name and the depth
of the scope that binds them (`State.ordinary`; `popScopesTo` forgets
those of a scope it closes), tags by their type, and members by their
structure or union and name. -/
structure Deprecations where
  globals : Std.HashMap Nat DeprecatedInfo := {}
  functions : Std.HashMap Nat DeprecatedInfo := {}
  locals : Std.HashMap String DeprecatedInfo := {}
  byScope : Std.HashMap (String × Nat) DeprecatedInfo := {}
  composites : Std.HashMap Nat DeprecatedInfo := {}
  enums : Std.HashMap Nat DeprecatedInfo := {}
  members : Std.HashMap (Nat × String) DeprecatedInfo := {}
  deriving Inhabited

/-- Whether no ordinary identifier denotes a deprecated entity (the
maps an ordinary identifier's deprecation is in are empty): almost every
program, whose uses and declarations are then not looked up (#539). -/
@[inline] def Deprecations.noOrdinary (ds : Deprecations) : Bool :=
  ds.globals.isEmpty && ds.functions.isEmpty && ds.locals.isEmpty && ds.byScope.isEmpty

/-- The parts of the elaboration `State` set when it starts and only read after. -/
structure StateConfig where
  target : Target
  dialect : Dialect
  opts : Options
  /-- The type `__builtin_va_list`. -/
  vaList : QualType := default
  /-- Files that the preprocessor marked as system headers; warnings in
  them are not reported. -/
  systemFiles : Std.HashSet String := {}
  deriving Inhabited

/-- The parts of the elaboration `State` about the translation unit as a whole
(its symbols, sections and file-scope entities), seldom changed. -/
structure StateLinkage where
  /-- The other names of the symbols of `globals` and `functions`
  (`Program.sharedGlobals`, `Program.sharedFunctions`), set by
  `resolveSymbols` at the end. -/
  sharedGlobals : Array GlobalVar := #[]
  /-- The typed initialisers of `sharedGlobals`, by index. -/
  sharedTypedInits : Std.HashMap Nat TypedSource.StaticObjInit := {}
  sharedFunctions : Array TypedSource.FunctionDecl := #[]
  /-- The file-scope `asm` statements, in order. -/
  fileAsms : Array Ast.FileAsm := #[]
  /-- The pragmas outside statement position, in order (`Program.pragmas`):
  those among the members of a structure inside a function are taken out
  as statements (`blockItems`). -/
  pragmas : Array Ast.Pragma := #[]
  /-- The number of redeclarations of objects and functions so far, each
  a position added to `declLocs` (`State.withDiagnosticsOf`). -/
  redeclarations : Nat := 0
  /-- The identifiers whose latest declaration with linkage is an implicit
  declaration of a function (`implicitDeclaration`), with its type. Each
  is bound in the block it is made in only (`implicitDepth`), but a later
  call of the identifier, written alone, where no declaration of it is
  visible, declares it again in that scope, with that type and without a
  warning, as GCC 14 does (black-box tests, #398); a later declaration of
  it with linkage (`declareFunction`, `declareObject`) ends this, so a
  call after that is an implicit declaration again. -/
  implicitLast : Std.HashMap String FunType := {}
  /-- The structures and unions that `_Atomic` was applied to while they
  were incomplete (`atomicVariant`): those atomic types have the base's
  layout, recorded as size and alignment 0 until the end of the
  translation unit (`Link.fixAtomics`). -/
  earlyAtomics : Std.HashSet Nat := {}
  /-- The atomic structure and union types formed so far, as GCC keeps
  them: one per composite, `const` and `volatile` qualifiers, and typedef
  name the qualifiers or `_Atomic` were applied to (`""` for none), laid
  out once, when first formed; `true` for one formed while the composite
  was incomplete (`atomicVariant`). -/
  atomicVariants : Std.HashMap (Nat × Bool × Bool × String) Bool := {}
  /-- Per composite and `const` and `volatile` qualifiers, whether the
  first atomic variant with them was formed while the composite was
  incomplete (`atomicVariant`). -/
  atomicVariantsCV : Std.HashMap (Nat × Bool × Bool) Bool := {}
  /-- The pointer types a parameter adjusted from a typedef of array or
  function type gets (`adjustParam`), by the typedef name and the
  pointee's unqualified type (`adjustedKey`), for the typedefs declared at
  any scope and `__builtin_va_list` when it is an array: diagnostics print
  such a pointer as a pointer (`showQualType`), and a pointer typedef of
  the same name but another pointee by its name. By name, each with the
  pointees recorded for it, unhashed and in no particular order: a record
  takes constant time whatever the pointee's depth or arity (sibling
  scopes may each redeclare the name with a pointee of their own), and a
  lookup compares the pointees by address first (`sameCType`). `shownName`
  looks here only when the typedef in scope does not decide (issue
  #234). -/
  adjustedNames : Std.HashMap String (Array CType) := {}
  /-- `localNames` outside every function definition: of the prototype
  scopes of declarations, which the AST does not keep. -/
  fileLocalNames : Std.HashMap String Nat := {}
  /-- The number of function definitions begun. -/
  definitions : Nat := 0
  /-- For each name and kind of owner (`State.owner`), how many
  definitions, or declarations, of the name have begun. -/
  ownerUses : Std.HashMap String Nat := {}
  /-- For each owner (`definition`, `declOwner`, or none) and role (the
  base, and whether in code checked but not evaluated), the next number of
  the generated symbols it owns (`freshOwned`). -/
  ownedNames : Std.HashMap String Nat := {}
  /-- How many times an entry of the composite or enum table has been
  replaced (`setComposite`, `setEnum`), or the qualifiers of a function
  merged (`FunctionDecl.typeQuals`): a tag defined or completed, or a function
  redeclared with a qualified function type, for a probe to tell whether
  it declared anything (`compoundAsList?`). -/
  tableEdits : Nat := 0
  /-- The prototypes of the libc builtins called so far, by C name: a
  declaration of the name must be compatible with it (`externCall`). -/
  builtinProtos : Std.HashMap String Ast.FunType := {}
  /-- The functions the frontend declared on first use (`externFunction`),
  by C name, which no declaration of the program has declared since: the
  index into `functions`, what calls it and the identifier of the
  refusals of its use (`externFunction`'s `what` and `inUseId`). The
  program's first declaration of the name declares that function
  (`declareFunction`), as in GCC, where the call and the declaration name
  one function (#389). -/
  madeFunctions : Std.HashMap String (Nat × String × String) := {}
  /-- The source regions written under `__extension__`. -/
  extRegions : Array (SrcPos × SrcPos) := #[]
  /-- The order of the translation unit's positions (`Ast.Program.sections`),
  from the tokens of `DeclSource`, for `SrcPos.within`. -/
  order : Ast.SectionIndex := {}
  /-- The external symbols the unit uses (`Ast.Program.usedExternals`),
  sorted: set at the end of the translation unit (`resolveSymbols`). -/
  usedExternals : Array String := #[]
  /-- Typing the argument of an `assume` attribute (`keepAssumeArg`), whose
  declarations of objects and functions the entities do not get: the type
  each declares is kept as written whatever its typedef names
  (`TypedSource.WrittenPart.declaredType`, #524). -/
  declaredTypesAll : Bool := false
  /-- The `gnu_inline` definitions a later definition replaced
  (`TypedSource.Program.replacedFunctions`), each as it was before the
  later one was declared, with the index of the first token of its body,
  by which they are put in source order at the end. -/
  replacedFunctions : Array (Nat × TypedSource.FunctionDecl) := #[]
  /-- The index of the first token of the body of each function defined
  so far (by its index in `functions`), for `replacedFunctions`. -/
  definedAt : Std.HashMap Nat Nat := {}
  /-- The system headers (by file) and profile diagnostics already reported
  in them: in a system header only the first use of each rejected class is
  reported (`profileCheck`), so that including `<stdatomic.h>` gives one
  diagnostic rather than one per declaration. -/
  profileReported : Std.HashSet (String × String) := {}
  deriving Inhabited

/-- The parts of the elaboration `State` about particular kinds of declarations
and types, seldom changed. -/
structure StateDecls where
  /-- With `--empty-params-as-void` (`Options.emptyParamsAsVoid`, #460),
  the functions (by name: every function has linkage, so a name with
  linkage is one function in the translation unit) whose last definition
  so far has an empty `()` (a `gnu_inline` definition may be replaced). Their type is C17's, without a prototype; a call
  with arguments of one of them is refused (`expr.call-args`). -/
  emptyParamDefs : Std.HashSet String := {}
  /-- Whether `#pragma STDC FENV_ACCESS ON` is in effect here (C11 7.6.1):
  the state the last such pragma of the file, or of the enclosing compound
  statements, set (`docs/AST.md`, *The floating-point environment*). -/
  fenvOn : Bool := false
  /-- Whether C23's `#pragma STDC FENV_ROUND FE_TONEAREST` is in effect
  here (C23 7.6.2), which `FENV_ACCESS ON` may not accompany (a constant
  rounding mode is not supported). -/
  fenvRoundNearest : Bool := false
  /-- For each function defined old-style (an identifier list, or `()`
  before C23) (by index), the promoted types of its parameters, against
  which a prototype is checked (C11 6.7.6.3p15). -/
  krDefs : Std.HashMap Nat (Array QualType) := {}
  /-- The functions defined old-style whose parameters GCC forgets, as the
  first declaration of one of its built-in library functions
  (`oldStyleBuiltin`, #389), by index: the composite of the types of the
  definition and the later declarations, which those must be compatible
  with. The function keeps the definition's type (without a prototype),
  which its parameters agree with (6.9.1), and the references made after a
  prototype have that prototype's composite (C11 6.2.7p4). -/
  krForgotten : Std.HashMap Nat FunType := {}
  /-- The functions defined old-style, as the first declaration of one of
  GCC's built-in library functions with a prototype that GCC keeps for the
  later declarations (`oldStyleBuiltin`, #389), by index: a later
  prototype is not supported. -/
  krBuiltinProto : Std.HashSet Nat := {}
  /-- The structures, unions and enums whose definitions are being
  elaborated (their member or enumerator lists are open), so that a nested
  definition of the same tag is rejected rather than taken for a
  completion of a forward declaration. -/
  definingComposites : Std.HashSet CompositeId := {}
  /-- With `Options.recordFolds`, the integer constant expressions folded
  so far (array sizes, enumerator values, case labels, bit-field widths,
  alignments, designators, static assertions), with their values. -/
  folds : Array (Ast.Expr × Int) := #[]
  definingEnums : Std.HashSet EnumId := {}
  /-- The composites with an atomic part (`containsAtomic`), recorded when
  each is completed (`noteAtomicContaining`). -/
  atomicContaining : Std.HashSet CompositeId := {}
  /-- The completed structures with a flexible array member, and the
  completed unions that contain one (through unions), computed once when
  each is completed (`containsFlexibleArray`). -/
  flexContaining : Std.HashSet CompositeId := {}
  /-- The objects (by index into `globals`) that some declaration gave an
  assembler name, even one equal to the C name. -/
  asmLabeledGlobals : Std.HashSet Nat := {}
  /-- The objects (by index into `globals`) whose alignment is at least
  their final type's (`Decl.finish`): some declaration of them has no
  `aligned` attribute, or has one where their type is incomplete. GCC
  lowers the alignment of the others to their `aligned` attributes'
  (#350): `long a __attribute__((aligned(4)));` is aligned to 4, while
  `struct S s __attribute__((aligned(2))); struct S { double d; };` is
  aligned to 8. -/
  typeAlignedGlobals : Std.HashSet Nat := {}
  /-- The objects (by index into `globals`) that some declaration gave the
  `common` attribute, and those it gave `nocommon`, each when it was not
  ignored for conflicting with the other (`declCommon`). -/
  commonSeen : Std.HashSet Nat := {}
  nocommonSeen : Std.HashSet Nat := {}
  /-- The hidden bounds of variable length array type names inside the
  size expressions of a parameter declarator (`int (*a)[sizeof (int[n])]`),
  and the compound literals there (`int (*a)[(int){n}]`, #510),
  elaborated before the function's context exists: the definition's body
  declares those its parameters' bounds evaluate (`Elab/Body.lean`,
  `functionBody`). -/
  protoLocals : Array Ast.LocalVar := #[]
  /-- The deprecated members of the structure or union whose members are
  being elaborated, by name (`structSpec` records them in
  `Deprecations.members`). -/
  pendingMemberDeps : Array (String × DeprecatedInfo) := #[]
  /-- The deprecated enumeration constants of the parameter list typed
  last (`funParams`): a function definition's body sees them again, with
  their deprecation (`elabFunctionDef`). -/
  paramScopeDeps : Array (String × DeprecatedInfo) := #[]
  deriving Inhabited

/-- The parts of the elaboration `State` about initialisers and particular
expressions, seldom changed. -/
structure StateInits where
  /-- The next key of an initialiser (`ITree.expr`): keys increase in the
  order initialisers are elaborated, which is initialiser-list order. -/
  initKey : Nat := 0
  /-- The number of times an initialiser replaced an earlier one, or empty
  braces (`ITree.setAt`'s `gone`): an initialiser as written whose typing
  left it unchanged has no item later ones override (`InitMarks`). -/
  initOverrides : Nat := 0
  /-- The reads of compound literals that `splitAlong` split, with their
  keys and their split form as written, which `initListItems` puts in place
  of them in the initialiser as written. -/
  initSplits : Array (TypedSource.Expr × Nat × TypedSource.Init) := #[]
  /-- The compound literals that an initialiser tree may read in more than
  one place: those whose reads `splitAlong` split, and those read by an
  initialiser placed over a GNU range (whose entry a later designator may
  split into pieces that each hold it). A literal not here is read by one
  entry of the tree, which an override that replaces it entirely removes,
  so that `placeItem` looks for its other reads in the tree only for the
  literals here (#380). Those of the object whose initialiser is being
  elaborated (`elabInitializerW`). -/
  initMultiReads : Std.HashSet String := {}
  /-- The number of times an item of an initialiser list initialised a
  subobject not after the previous item's (`pathAfter`): an initialiser
  without one, nor overrides, has its explicit initialisers in layout
  order, in list order (`InitMarks`). -/
  initDisorder : Nat := 0
  /-- The number of expressions of initialisers (and of designators'
  indices) that may name a symbol (`TypedSource.Expr.constantOnly`): an
  initialiser that adds none names none (`InitMarks.symbolFree`). -/
  initSymbols : Nat := 0
  /-- The initialisers of objects with static storage that name no symbol
  (`InitMarks.symbolFree`), by their first key (`TypedSource.Init.firstKey?`),
  which renaming leaves as they are (`resolveSymbols`). -/
  symbolFreeInits : Std.HashSet Nat := {}
  /-- With `--empty-params-as-void`, the calls with arguments whose callee
  designates a function (but those the prototype `(void)` refuses
  already): its name, the call's position and its number of arguments.
  `finish` refuses those of a function whose last definition has an
  empty `()`.
  Like the diagnostics, they are kept when the code that made them is
  rolled back (`State.withDiagnosticsOf`, `State.withErrorsOf`). -/
  argCalls : Array (String × SrcPos × Nat) := #[]
  /-- The function types declared with a result of an aligned type (`L f
  (void)` for `typedef long L __attribute__((aligned(16)))`), with that
  alignment, which the function type does not keep (its result type is
  unqualified) and GCC gives the value of a call (`__alignof__ (f ())`,
  `Elab/Alignof.lean`), and the name of the function the declaration
  declares, if it declares one (not for a typedef, a pointer or a
  parameter). -/
  alignedResults : Array (Ast.FunType × Nat × Option String) := #[]
  /-- The alignment of the aligned type GCC gives a value whose node's type
  does not keep it (`Quals.align`; an rvalue's type has none), by the
  position of the node: a `va_arg` of an aligned type, and the read of a
  named constant (C23 `constexpr`) declared with one, which is its value
  (`Elab/Alignof.lean`). -/
  valueAligns : Std.HashMap SrcPos Nat := {}
  /-- The alignment of the value of each call of a function named in it
  whose visible declarations give it (`Scope.resultAligns`, 0 for the
  result type's own), by the position of the call's node: recorded where
  the call is typed, in its scope (a block-scope declaration in a
  statement expression is no longer visible after it: `__alignof__ (({ L
  f (void); f (); }))`, Codex review of #548). -/
  callResultAligns : Std.HashMap SrcPos Nat := {}
  /-- The positions of the statement expressions that GCC folds to an
  lvalue past a `sizeof` or `_Alignof` marked as having dropped a size
  expression (`erasedVM`), which the frontend keeps as values, so that the
  marked node stays in the document (`Elab/Body.lean`, `stmtExprBody`): a
  use of one that needs the lvalue is refused
  (`unsupported.stmt-expr-lvalue-erased-vm`, `erasedVMLvalueUse`). -/
  erasedVMLvalues : Std.HashSet SrcPos := {}
  /-- The positions of the statement expressions whose items are all null
  statements without attributes but one (`({ 0; })`, `({ ; i++; })`),
  whose side effects GCC takes as that item's, where another declaration
  or statement, which the typed tree may not show (`({ static int s; 0;
  })`), would give it some (`Elab/Alignof.lean`, `gccEffects`). -/
  aloneStmtExprs : Std.HashSet SrcPos := {}
  /-- Whether a `typeof` of an expression has been typed: its type has no
  typedef name (`QualType.written`) at the top, where GCC's type keeps the
  one the operand's type has, so that GCC's type identity, which tells
  typedef names apart, may differ from what the names recorded show
  (`Elab/Alignof.lean`, `gccSameType?`). Kept through rollbacks
  (`withDiagnosticsOf`). -/
  typeofExprSeen : Bool := false
  /-- What `typeof` and `__auto_type` of an expression that is not an
  lvalue need to tell whether GCC gives its type `may_alias`, which the
  types of rvalues do not record (`Quals.mayAlias`; `Elab.operandMayAlias`):
  whether a type has been given the attribute (`applyMayAlias`); the
  typedef names declared with a `may_alias` type, which an rvalue's type
  may keep (`QualType.written`); and the positions of the casts to a
  `may_alias` type (and of `va_arg` of one). Kept through rollbacks
  (`withDiagnosticsOf`). -/
  mayAliasSeen : Bool := false
  mayAliasTypedefs : Std.HashSet String := {}
  mayAliasRvals : Std.HashSet SrcPos := {}
  /-- The result types of the function types formed whose result type,
  as declared, is `may_alias` (which the function type does not keep, its
  result type being unqualified), each once: GCC gives a call's value the
  type as declared, so a call whose result type is one of them may have a
  `may_alias` type (`Elab.rvalueMayAlias`). -/
  mayAliasResults : Array CType := #[]
  /-- In the initialiser of a `constexpr` object (`constexprObject`), which is
  constant like a static one, whatever the object's storage
  (`compoundAsList?`), and where, the declaration being underspecified, no
  tag may be declared (C23 6.7.1p12, 6.7.2.3;
  `decl.constexpr-tag-definition`). -/
  inConstexprInit : Bool := false
  deriving Inhabited

/-- The parts of the elaboration `State` that are the program's tables: its
types, objects, functions, strings and symbols. -/
structure StateTables where
  composites : Array Composite := #[]
  enums : Array EnumInfo := #[]
  globals : Array GlobalVar := #[]
  functions : Array TypedSource.FunctionDecl := #[]
  strings : Array StringData := #[]
  /-- The typed initialiser of each object of `globals` that has one, by
  index (`TypedSource.Program.globalInits`). -/
  typedInits : Std.HashMap Nat TypedSource.StaticObjInit := {}
  /-- Every identifier with external or internal linkage declared so far,
  including at block scope (C11 6.2.2p4 refers to these). -/
  linked : Std.HashMap String OrdBinding := {}
  /-- The first entity of each symbol in `globals`, `functions` and
  `strings`. Several C names may share a symbol through assembler names;
  `resolveSymbols` makes them one entity at the end. -/
  symbols : Std.HashMap String SymOwner := {}
  /-- While an operand that `discarded` discards is typed, for each symbol
  whose entry in `symbols` the operand changed, whether `symbols` had it
  before the operand (`noteSymbol`): what `State.discarding` asks of the
  state before it, which `discarded` therefore does not keep (#397); `none`
  outside every such operand. -/
  symbolsBefore : Option (Std.HashMap String Bool) := none
  /-- While an operand that `discarded` discards is typed, the names whose
  entry in `linked` the operand set to an object (`noteLinked`): those
  `State.discarding` may erase, so that it need not go through every name
  of the translation unit (#408); `none` outside every such operand. -/
  linkedObjects : Option (Array String) := none
  deriving Inhabited

/-- The parts of the elaboration `State` about scopes and bindings, and the
declaration being elaborated. -/
structure StateScopes where
  /-- Innermost last; index 0 is file scope. -/
  scopes : Array Scope := #[{ kind := .file }]
  /-- The bindings of ordinary identifiers and of tags in the open scopes. -/
  ordinary : ScopedMap OrdBinding := {}
  tags : ScopedMap TagBinding := {}
  /-- The generated names (issue #405): for each role (the base of the
  name, `x`, `__compound_literal`, `__vla_bound`, and whether it is in
  code checked but not evaluated, `sourceDepth`), the next number of the
  automatic objects and temporaries of the function definition being
  elaborated, from its declarator on (`State.definition`); outside one,
  `fileLocalNames`'s (`freshLocalSlot`). -/
  localNames : Std.HashMap String Nat := {}
  /-- The function definition being elaborated, from its declarator on:
  the owner it is of the strings, lifted objects and compound literals
  made in it (`freshOwned`, `State.owner`), and its place among the unit's
  definitions (from 1; `freshTemp`). -/
  definition : Option (String × Nat) := none
  /-- Outside a function definition, the owner (`State.owner`) that the
  file-scope declarator being elaborated is (`declOne`), or else the
  first of its declaration, of the strings and compound literals made
  there (`freshOwned`). -/
  declOwner : Option String := none
  /-- Whether `declOwner` is already the first declarator's, which the
  declaration's specifiers were elaborated with, for `declOne` not to
  count that declarator again. -/
  declOwnerFirst : Bool := false
  /-- How many expressions checked but not evaluated (`typedOnly`) are
  being typed: inside one, generated names are typing's own (numbered
  `sN`, `freshLocalSlot`, `freshOwned`), and what it makes goes to
  `sourceOnly`. -/
  sourceDepth : Nat := 0
  /-- What the declarations' scopes and provenance come from
  (`DeclScopes`, `declaredAt`). -/
  declScopes : DeclScopes := {}
  /-- The entities declared `deprecated` (#473). -/
  deprecations : Deprecations := {}
  /-- The name, position and deprecation (`noteDeclaration`) of the
  ordinary declaration being elaborated, until it binds the name
  (`bindOrdinaryIn`) or ends. -/
  pendingDeprecation : Option (String × SrcPos × Option (Option String)) := none
  deriving Inhabited

/-- The parts of the elaboration `State` used in function bodies and the
declarations in them. -/
structure StateBody where
  /-- Per function (by index), what its declarations so far say
  (`FunAux`). -/
  funAux : Std.HashMap Nat FunAux := {}
  /-- The functions whose bodies use `__builtin_va_arg_pack` or
  `__builtin_va_arg_pack_len`, with the first use: each must end up an
  inline definition only (`finish`). -/
  vaArgPackUses : Array (String × String × SrcPos) := #[]
  /-- The values of the `constexpr` objects with static storage, by
  reference key (`linkKey`) (C23 6.7.1); they are named constants in
  constant expressions (6.6). -/
  constants : Std.HashMap String StaticInit := {}
  /-- The size expressions of the variable length array declarators
  elaborated so far whose hidden bounds are not yet set by a statement:
  each bound's name, its (rvalue) size expression and position. The
  declaration, type name or parameter list that contains the declarators
  takes them (`Elab/Body.lean`, `takeBounds`). -/
  pendingBounds : Array (String × TypedSource.Expr × SrcPos) := #[]
  /-- The number of size expressions of variable length array declarators,
  and of `typeof` operands of variably modified type that are evaluated,
  typed so far (each time one is pushed to `pendingBounds`), wherever they
  are. A `sizeof` or `_Alignof` whose operand the AST does not keep marks
  its node (`Ast.ExprNode.sizeofType`, `erasedVM`) when this count grew
  while its operand was typed: that operand had one, which is then not in
  the AST (`Elab/Body.lean`, `sizeofValue`). A rollback that keeps the
  diagnostics keeps the count too (`withErrorsOf`, `withDigestsOf`): the
  source had what was typed, even when it is not typed again (a compound
  literal rewritten as its initialiser list, `compoundAsList?`). -/
  vmSizeExprs : Nat := 0
  /-- The objects and functions that the identifiers typed so far denote,
  where they are used in the sense of C11 6.9p5 (`noteUse`): by key
  (`linkKey`), or by C name and symbol for an entity with external linkage
  that a rollback discarded (`discardedUse`, `State.usesSince`). An operand that 6.9p5 exempts
  (the operand of `sizeof` or `_Alignof` whose result is an integer
  constant, of a `typeof` whose result is not variably modified, and in
  C23 a generic selection's controlling expression and other associations)
  takes back what it added (`Elab/Body.lean`, `exemptUses`). Every other
  rollback keeps it: an identifier is used where it is written, whether or
  not what was typed is kept. At the end of the translation unit the keys
  of the entities with external linkage become `usedExternals`
  (`resolveSymbols`). -/
  extUses : Std.HashSet String := {}
  /-- The automatic objects of the current function, by unique name, that
  could not have been declared `register` because the source takes their
  address (`LocalVar.notRegisterable`, `noteAddress`). Kept by every
  rollback of work that is checked but not evaluated
  (`State.withDiagnosticsOf`): an address taken in an unevaluated operand
  is taken all the same (C17 6.5.3.2p1 holds there too). -/
  addrTaken : Std.HashSet String := {}
  /-- While a static initialiser of a structure with a flexible array
  member is resolved (`elabStaticInit`): the structure's composite and its
  members with that member as an array long enough for any initialiser.
  Only the initialiser's own traversal (`aggKind`) sees them; expressions
  inside it are elaborated without them (`withoutInitFlex`), so that they
  see the member's declared, incomplete type. -/
  initFlex : Option (Nat × Array Member) := none
  /-- In a static initialiser, which has no automatic objects: a
  block-scope static of variably modified type is referred to as the global
  it is lifted to, without the bounds of its declared type
  (`FnCtx.staticViews`). Only its address can be used there. -/
  inStaticInit : Bool := false
  deriving Inhabited

/-- The parts of the elaboration `State` that the typed tree keeps beside the
program: what was written and what typing dropped. -/
structure StateTyped where
  /-- What `typedOnly` kept of the expressions it typed
  (`TypedSource.Program.sourceOnly`). -/
  sourceOnly : TypedSource.SourceOnly := {}
  /-- The operands of `typeof` typed so far that are not evaluated, in
  source order (`TypedSource.FunctionBody.typeofOperands`,
  `TypedSource.Program.typeofOperands`): each entry is reserved before its
  operand is typed, so that an operand comes before those inside it, and
  is `none` for an operand that is evaluated after all. -/
  typeofOperands : Array (Option TypedSource.Expr) := #[]
  /-- The integer constant expressions typed so far whose values the AST
  holds folded (`TypedSource.ConstExpr`; `keepConst`), in the order typing
  made them: `TypedSource.FunctionBody.constExprs` and
  `TypedSource.Program.constExprs` have them in source order. -/
  constExprs : Array TypedSource.ConstExpr := #[]
  /-- The parts of declarations and type names typed so far that the AST
  does not hold (`TypedSource.WrittenPart`), in the order typing made
  them, as `constExprs`. -/
  writtenParts : Array TypedSource.WrittenPart := #[]
  /-- The arguments as written of the builtin call being typed that typing
  folded into it (`TypedSource.ExprNode.foldedArgs`), in order: each call
  takes those it pushed (`withFoldedArgs`). -/
  foldedArgs : Array TypedSource.Expr := #[]
  /-- The positions of the `[*]` array declarators elaborated so far in
  the parameter being elaborated (`funParams`, `ParamInfo.stars`), which a
  definition's own parameters may not have anywhere (6.7.6.2p4). -/
  starUses : Array SrcPos := #[]
  /-- Whether the statement expression about to be elaborated is an `asm`
  output or memory operand (through parentheses), whose lvalue GCC takes
  as the operand even when it is qualified (`Elab.stmtExprKeepsLvalue`). -/
  asmStmtExprOperand : Bool := false
  /-- In the type name of a `sizeof` or `_Alignof` at file scope, whose
  variably modified types are allowed when their bounds are not evaluated:
  `sizeof (int (*)[n])` (C11 6.7.6.2p2 constrains identifiers only). -/
  vmTypeName : Bool := false
  /-- The prototype scopes open, innermost first (`ProtoParams`). -/
  protoParams : List ProtoParams := []
  deriving Inhabited

/-- The state of elaboration. Its fields are in parent structures, 25
fields at most each, so that each change of the state copies few
fields (#539). Where the compiler cannot update a structure in place (a
change written where its fields are read before it), it increments and
decrements the reference count of each of its fields, so this keeps the
code of each change small too: with 44 fields of its own, the state's
changes were most of the code of the hot elaboration functions (ledger 72). -/
structure State extends StateConfig, StateLinkage, StateDecls, StateInits, StateTables, StateScopes,
    StateBody, StateTyped where
  diags : Array Diagnostic := #[]
  errors : Nat := 0
  /-- The function definition being elaborated, if any. -/
  fn : Option FnCtx := none
  /-- The nodes of types decided variably modified or not (`isVMM`). -/
  nonVM : TypeMemo.Cache TypeMemo.vmDag := TypeMemo.Cache.empty _
  /-- The array types formed by declarators, with their `chainInfo`
  (`TypeMemo.ChainMemo`, `recordArray`), for `typeLayout` and
  `checkRestrict` (issue #239). -/
  chains : Squash TypeMemo.ChainMemo := Squash.mk .empty
  deriving Inhabited

/-! Setters of single fields of the state, not inlined: an update of one
field written inline (`modify fun s => { s with f := v }`) compiles, where
the state's fields are read before it, to a reference count increment and
decrement for each of the state's fields, which is most of the code of
small hot functions (ledger 72). A setter updates the state in place. -/

@[noinline] def State.setPragmas (s : State) (v : Array Ast.Pragma) : State := { s with pragmas := v }
@[noinline] def State.setPendingBounds (s : State) (v : Array (String × TypedSource.Expr × SrcPos)) : State :=
  { s with pendingBounds := v }
@[noinline] def State.setPendingDeprecation (s : State) (v : Option (String × SrcPos × Option (Option String))) :
    State := { s with pendingDeprecation := v }

/-- `noteDeclaration`, for the entity `b` that `name` is bound to at `depth`. -/
def State.noteDeprecation (s : State) (name : String) (depth : Nat) (b : OrdBinding)
    (pos : SrcPos) (dep : Option (Option String)) : State :=
  let ds := s.deprecations
  if dep.isNone && ds.noOrdinary then s else
  let old := match b with
    | .global idx => ds.globals[idx]?
    | .function idx => ds.functions[idx]?
    | .local u _ => ds.locals[u]?
    | .typedef _ | .enumConst .. => ds.byScope[(name, depth)]?
  if dep.isNone && old.isNone then s else
  let declared := match b with | .typedef _ => none | _ => some pos
  let info := DeprecatedInfo.update old { name, msg := dep.getD none, declared }
  { s with deprecations := match b with
    | .global idx => { ds with globals := ds.globals.insert idx info }
    | .function idx => { ds with functions := ds.functions.insert idx info }
    | .local u _ => { ds with locals := ds.locals.insert u info }
    | .typedef _ | .enumConst .. => { ds with byScope := ds.byScope.insert (name, depth) info } }

abbrev ElabM := EStateM Unit State

/-- A typed expression, as typing builds it (`TypedSource.Expr`). -/
abbrev AExpr := TypedSource.Expr

instance : Inhabited (ElabM α) := ⟨throw ()⟩

def rangeAt (p : SrcPos) : Option SrcRange := some ⟨p, p⟩

/-- Warnings that are reported in system headers too: `const.overflow`
(C17 6.6p4: a core that rejects programs whose constant folding overflowed
must see it wherever the constant is, lean-c-frontend#20). -/
def reportedInSystemHeaders (id : String) : Bool := id == "const.overflow"

def report (d : Diagnostic) : ElabM Unit := modify fun s =>
  let inSystem := match d.range with
    | some r => s.systemFiles.contains r.start.file && !reportedInSystemHeaders d.id
    | none => false
  if d.severity == .warning && (s.opts.noWarnings || inSystem) then s
  else { s with diags := s.diags.push d,
                errors := if d.severity == .error then s.errors + 1 else s.errors }

def error (pos : SrcPos) (id msg : String) : ElabM Unit :=
  report (.error id msg (rangeAt pos))

def warn (pos : SrcPos) (id msg : String) : ElabM Unit :=
  report (.warning id msg (rangeAt pos))

/-- Report an error and abandon the current declaration or statement. -/
def fail (pos : SrcPos) (id msg : String) : ElabM α := do
  error pos id msg
  throw ()

/-- A diagnostic for an error that `-fpermissive` downgrades to a warning. -/
def permissiveError (pos : SrcPos) (id msg : String) : ElabM Unit := do
  if (← get).opts.permissive then warn pos id msg else error pos id msg

/-! ## Warnings that GCC names (#473) -/

/-- Whether warnings are not reported at `pos`: under `-w`, or in a system
header (as `report` drops them). -/
def quietAt (pos : SrcPos) : ElabM Bool := do
  let s ← get
  return s.opts.noWarnings || s.systemFiles.contains pos.file

/-- What a diagnostic at `pos` that GCC's warning `n` controls is under the
warning options (`WarningState.outcome`): none, a warning (`some false`) or
an error (`some true`). `baseError`: it is an error without them. -/
def namedOutcome (n : WarningName) (baseError : Bool) (pos : SrcPos) : ElabM (Option Bool) := do
  return ((← get).opts.warningState n).outcome baseError (← quietAt pos)

/-- Report the diagnostic `d` with the outcome `o` (`namedOutcome`): not at
all, as a warning or as an error. -/
def reportOutcome (o : Option Bool) (d : Diagnostic) : ElabM Unit :=
  match o with
  | none => pure ()
  | some e => report { d with severity := if e then .error else .warning }

/-- A diagnostic that GCC's warning `n` controls, an error without warning
options when `baseError`: reported as the warning options make it
(`namedOutcome`). Whether it is an error. -/
def namedDiag (n : WarningName) (baseError : Bool) (pos : SrcPos) (id msg : String) : ElabM Bool := do
  let o ← namedOutcome n baseError pos
  reportOutcome o (.warning id msg (rangeAt pos))
  return o == some true

/-- One of the errors that GCC 14 makes of its warning `n` by default
(`-Wimplicit-function-declaration`, `-Wimplicit-int`, `-Wint-conversion`,
`-Wincompatible-pointer-types`), which `-fpermissive` makes a warning, and
the warning options change as GCC's (`namedDiag`). Whether it is an error:
when it is not, the program is accepted, as with `-fpermissive`. -/
def permerror (n : WarningName) (pos : SrcPos) (id msg : String) : ElabM Bool := do
  namedDiag n (!(← get).opts.permissive) pos id msg

/-- Whether the error of `permerror n` at `pos` would be one. -/
def permerrorIsError (n : WarningName) (pos : SrcPos) : ElabM Bool := do
  return (← namedOutcome n (!(← get).opts.permissive) pos) == some true

/-! ## Deprecated entities (#473) -/

/-- The binding of `name`, with the depth of the scope that binds it. -/
def lookupOrdinaryDepth (name : String) : ElabM (Option (Nat × OrdBinding)) :=
  return (← get).ordinary.findDepth? name

/-- Warn at `pos` about a use of the deprecated entity `info`, as GCC 14's
-Wdeprecated-declarations (`warn.deprecated`), which the warning options
control (`namedDiag`). -/
def warnDeprecated (pos : SrcPos) (info : DeprecatedInfo) : ElabM Unit := do
  let what := if info.name.isEmpty then "type" else s!"'{info.name}'"
  let msg := match info.msg with
    | some m => s!"{what} is deprecated: {m}"
    | none => s!"{what} is deprecated"
  let notes : List DiagNote := match info.declared with
    | some p => [{ range := rangeAt p, message := "declared here" }]
    | none => []
  let o ← namedOutcome .deprecatedDeclarations false pos
  reportOutcome o { (Diagnostic.warning "warn.deprecated" msg (rangeAt pos)) with notes }

/-- The deprecation of the entity the ordinary identifier `name` denotes,
bound at `depth` as `b`, if it is deprecated. -/
def ordinaryDeprecation? (name : String) (depth : Nat) (b : OrdBinding) : ElabM (Option DeprecatedInfo) := do
  let ds := (← get).deprecations
  return match b with
    | .global idx => ds.globals[idx]?
    | .function idx => ds.functions[idx]?
    | .local u _ => ds.locals[u]?
    | .typedef _ | .enumConst .. => ds.byScope[(name, depth)]?

/-- Record that the entity the ordinary identifier `name` denotes is
declared again at `pos`, deprecated (with the message, if any) when `dep`
is some: a deprecated entity stays deprecated, and the note shows its
latest declaration. -/
def noteDeclaration (name : String) (pos : SrcPos) (dep : Option (Option String)) : ElabM Unit := do
  -- (Nothing to record: not deprecated, nor deprecated before.)
  if dep.isNone && (← get).deprecations.noOrdinary then return
  let some (depth, b) ← lookupOrdinaryDepth name | return
  modify (·.noteDeprecation name depth b pos dep)

/-- Warn at `pos` if the ordinary identifier `name`, used there, denotes a
deprecated entity. -/
def checkDeprecatedUse (name : String) (pos : SrcPos) : ElabM Unit := do
  if (← get).deprecations.noOrdinary then return
  let some (depth, b) ← lookupOrdinaryDepth name | return
  if let some info ← ordinaryDeprecation? name depth b then warnDeprecated pos info

/-- The deprecation of a structure, union or enumeration type, if its tag
is deprecated. -/
def typeDeprecation? (t : CType) : ElabM (Option DeprecatedInfo) := do
  let ds := (← get).deprecations
  return match t with
    | .composite id => ds.composites[id]?
    | .enum id => ds.enums[id]?
    | _ => none

/-- Warn at `pos` if the member `name` of the structure or union `id` is
deprecated. -/
def checkDeprecatedMember (id : Nat) (name : String) (pos : SrcPos) : ElabM Unit := do
  let ms := (← get).deprecations.members
  if ms.isEmpty then return
  if let some info := ms[(id, name)]? then warnDeprecated pos info

/-! ## Elaboration profiles -/

/-- Whether the elaboration profile rejects `f`. -/
@[inline] def rejects (f : ProfileFeature) : ElabM Bool := return (← get).opts.profile.rejects f

/-- Report a use of the rejected class `f` at `pos` (`profile.NAME`), once per
class in each system header. -/
def profileError (pos : SrcPos) (f : ProfileFeature) (what : String := "") : ElabM Unit := do
  let s ← get
  if s.systemFiles.contains pos.file then
    if s.profileReported.contains (pos.file, f.name) then
      -- Counted as an error, so that elaboration fails, but not reported
      -- again.
      modify fun s => { s with errors := s.errors + 1 }
      return
    modify fun s => { s with profileReported := s.profileReported.insert (pos.file, f.name) }
  error pos f.diagId (Profile.message f what)

/-- Reject a use of `f` at `pos` if the profile rejects it. Elaboration
continues as without the profile (so that one rejected use, such as an
`_Atomic` typedef, does not cause errors at every later use), but it fails:
an error has been reported. -/
def profileCheck (pos : SrcPos) (f : ProfileFeature) (what : String := "") : ElabM Unit := do
  if (← rejects f) then profileError pos f what

/-- Reject a use of a class that is not supported at all (`long double`
values, `_BitInt`): with the profile's diagnostic when the profile rejects
the class, so that a consumer sees only `profile.*` identifiers for the
classes it rejects, and otherwise with `unsupported.*`. -/
def failUnsupported (pos : SrcPos) (f : ProfileFeature) (id msg : String) : ElabM α := do
  if (← rejects f) then
    profileError pos f
    throw ()
  fail pos id msg

/-- Whether `pos` is in a system header. -/
@[inline] def inSystemHeader (pos : SrcPos) : ElabM Bool := return (← get).systemFiles.contains pos.file

/-- Reject an assembler name (asm label) written at `pos` on a declaration
if the profile rejects `asm-label` (`ProfileFeature.asmLabel`), unless the
declaration is in a system header (glibc's `__REDIRECT`). -/
def asmLabelCheck (pos : SrcPos) (what : String := "") : ElabM Unit := do
  unless ← inSystemHeader pos do profileCheck pos .asmLabel what

/-- An assembler name that is not supported at all (on a block-scope object
not declared `register`, on a `constexpr` object): `profile.asm-label` when
the profile rejects the class (outside system headers), and otherwise
`id`. -/
def failAsmLabel (pos : SrcPos) (id msg : String) : ElabM α := do
  if (← rejects .asmLabel) && !(← inSystemHeader pos) then
    profileError pos .asmLabel
    throw ()
  fail pos id msg

/-- As `failUnsupported`, but only reporting the error. -/
def errorUnsupported (pos : SrcPos) (f : ProfileFeature) (id msg : String) : ElabM Unit := do
  if (← rejects f) then profileError pos f else error pos id msg

/-- The addresses taken (`State.addrTaken`) in `s0`, and those of the later
state `s1` that are of objects `s0` has: a rollback forgets the objects
declared since (their unique names may be given again, `uniqueLocal`), and
must forget the addresses taken of them. -/
def State.survivingAddrs (s0 s1 : State) : Std.HashSet String :=
  if s1.addrTaken.size == s0.addrTaken.size then s0.addrTaken else
  match s0.fn with
  | none => s0.addrTaken
  | some c => s1.addrTaken.fold (init := s0.addrTaken) fun acc n =>
      if c.usedNames.contains n then acc.insert n else acc

/-- A use (`State.extUses`) of an entity with external linkage that a
rollback discarded, by its C name and its symbol (`State.usesSince`). -/
def discardedUse (name sym : String) : String := s!"\x01{name}\x00{sym}"

/-- The uses `u` (`State.extUses`) added to `init`, for a rollback from
`s1` that discards the objects from index `g0` on (and the functions from
`f0` on, if given), as `State.usesSince` keeps them. -/
def State.keepUses (s1 : State) (g0 : Nat) (f0 : Option Nat) (u init : Std.HashSet String) :
    Std.HashSet String :=
  let gone (ext weak : Bool) (name sym : String) (acc : Std.HashSet String) :=
    if ext && !weak then acc.insert (discardedUse name sym) else acc
  u.fold (init := init) fun acc k =>
    if acc.contains k then acc else
    if !k.startsWith "\x00" then acc.insert k else
    match (k.drop 2).toNat? with
    | none => acc.insert k
    | some i =>
      if k.startsWith "\x00f" then
        if f0.all (i < ·) then acc.insert k else
        match s1.functions[i]? with
        | some f => gone (f.linkage == .external) f.attrs.weak f.name f.symbol acc
        | none => acc
      else
        if i < g0 then acc.insert k else
        match s1.globals[i]? with
        | some g => gone (g.linkage == .external) g.attrs.weak g.name g.symbol acc
        | none => acc

/-- The uses (`State.extUses`) of the later state `s1`, for a rollback to
`s0` that discards the objects (and, unless `keepFunctions`, the
functions) that `s1` added: a use of one of those with external linkage is
kept by its C name and its symbol (`discardedUse`), as the identifier was
used all the same, and a later declaration of the name with linkage
denotes the same entity (C11 6.2.2p4); a weak one is dropped, as a weak
symbol may stay undefined; another is kept by its key. (`s1` has every use
of `s0`: only an exempt operand takes uses back, `exemptUses`, and only
those added within it.) -/
def State.usesSince (s0 s1 : State) (keepFunctions : Bool := false) : Std.HashSet String :=
  if s1.extUses.size == s0.extUses.size then s0.extUses else
  -- Nothing discarded: every key still names its entity.
  if s1.globals.size ≤ s0.globals.size && (keepFunctions || s1.functions.size ≤ s0.functions.size) then
    s1.extUses else
  s1.keepUses s0.globals.size (if keepFunctions then none else some s0.functions.size) s1.extUses s0.extUses

/-- The state `s0` with the digests of the files that the later state `s1`
computed for the declarations' provenance (`DeclScopes.digests`): a
rollback of work that is typed again or dropped (`initArrayLength`,
`compoundAsList?`, `asmByteImm`), whose declarations are discarded with the
rest of it, but whose files need not be hashed again. -/
def State.withDigestsOf (s0 s1 : State) : State :=
  { s0 with declScopes := { s0.declScopes with digests := s1.declScopes.digests },
            vmSizeExprs := s1.vmSizeExprs, extUses := s0.usesSince s1 }

/-- The state `s0` with the diagnostics of the later state `s1`: a
rollback that keeps diagnostics, for code that is checked but not part of
the program (`typedOnly`: the payload string of `__builtin_nan`). The record of the
profile errors reported (`profileReported`) is kept with them, so that a
system header still gets one error per class, and so are the positions of
redeclarations (`declLocs`) and the alignments they give objects and
functions, the addresses taken of the objects that `s0` has
(`survivingAddrs`, and in the prototype scopes open, `protoParams`), and
the digests of the files hashed for the declarations' provenance
(`DeclScopes.digests`), which need not be computed again. -/
def State.withDiagnosticsOf (s0 s1 : State) : State :=
  let s := { s0 with diags := s1.diags, errors := s1.errors, profileReported := s1.profileReported,
                     extUses := s0.usesSince s1,
                     -- And the calls that may be refused at the end (`argCalls`).
                     argCalls := s1.argCalls, emptyParamDefs := s1.emptyParamDefs,
                     -- And the addresses taken (`State.addrTaken`).
                     addrTaken := s0.survivingAddrs s1, protoParams := s1.protoParams,
                     declScopes := { s0.declScopes with digests := s1.declScopes.digests },
                     typeofExprSeen := s0.typeofExprSeen || s1.typeofExprSeen,
                     mayAliasSeen := s0.mayAliasSeen || s1.mayAliasSeen,
                     mayAliasTypedefs := s1.mayAliasTypedefs, mayAliasRvals := s1.mayAliasRvals,
                     mayAliasResults := s1.mayAliasResults }
  -- The positions of the redeclarations of objects and functions declared
  -- before (`declLocs`, every declaration) are kept too: a declaration in
  -- code that is checked but not part of the program still declares the entity.
  if s1.redeclarations == s0.redeclarations then s else
  { s with
    -- So are the alignments they give (GCC applies them).
    globals := s0.globals.mapIdx fun i g => match s1.globals[i]? with
      | some g1 => { g with declLocs := g1.declLocs, align := g1.align, explicitAlign := g1.explicitAlign }
      | none => g,
    -- And a function's alignment from an `aligned` attribute there (GCC
    -- applies it too, `.align 32`), with the declarations that give it.
    functions := s0.functions.mapIdx fun i f => match s1.functions[i]? with
      -- And the qualifiers a redeclaration with a qualified function type
      -- gives it (`FunctionDecl.typeQuals`; GCC applies them too).
      | some f1 => { f with declLocs := f1.declLocs, align := f1.align, typeQuals := f1.typeQuals }
      | none => f,
    redeclarations := s1.redeclarations }

/-- The state `s0` with the errors that the later state `s1` added: a
rollback of work that is not done again (a compound literal's type name,
`compoundAsList?`, that declares nothing), which discards its other effects but must keep its
errors (the rejection of a profile class, or a constraint violation in a
statement expression that recovered, such as `expr.register-address`), the
record of the profile errors reported, and, for the same reason, the
addresses taken of the objects that `s0` has (`survivingAddrs`,
`protoParams`); and the digests computed (`DeclScopes.digests`), as
`withDiagnosticsOf` keeps them. -/
def State.withErrorsOf (s0 s1 : State) : State :=
  let added := (s1.diags.extract s0.diags.size s1.diags.size).filter (·.severity == .error)
  { s0 with diags := s0.diags ++ added, errors := s0.errors + added.size,
            profileReported := s1.profileReported, addrTaken := s0.survivingAddrs s1,
            protoParams := s1.protoParams, vmSizeExprs := s1.vmSizeExprs, extUses := s0.usesSince s1,
            argCalls := s1.argCalls, emptyParamDefs := s1.emptyParamDefs,
            declScopes := { s0.declScopes with digests := s1.declScopes.digests } }

/-- Run `x`; if it fails, run `recover`. Diagnostics are kept. -/
def recovering (x : ElabM α) (recover : ElabM α) : ElabM α :=
  tryCatch x fun _ => recover

/-- Run `x` for its diagnostics only: every other change it makes to the
state is undone, whether it succeeds or fails. -/
def checkOnly (x : ElabM α) : ElabM Unit := do
  let s ← get
  let restore := fun (s' : State) => set (s.withDiagnosticsOf s')
  try
    let _ ← x
    restore (← get)
  catch e =>
    restore (← get)
    throw e

/-- The key by which references name global `idx` (or function `idx`)
until the end of the translation unit. It starts with a NUL character,
which no symbol contains. -/
def linkKey (isFunction : Bool) (idx : Nat) : String :=
  s!"\x00{if isFunction then "f" else "g"}{idx}"

/-- The index `i < size` whose key is `k` (`linkKey isFunction i == k`), if
there is one: what a search of every index below `size` finds, without
the search, which every call made when it looked for its callee (#551). -/
def linkKeyIdx? (isFunction : Bool) (size : Nat) (k : String) : Option Nat :=
  if k.startsWith (if isFunction then "\x00f" else "\x00g") then
    match (k.drop 2).toNat? with
    | some i => if i < size && linkKey isFunction i == k then some i else none
    | none => none
  else none

/-- The references to the objects with static storage that
`State.discarding` moves from `s1` to the source-only storage (those from
the `g0`-th on), by their symbols rather than by their keys (`linkKey`),
which later objects of the program reuse: `none` when it moves none. -/
def State.movedGlobals (g0 : Nat) (s1 : State) : Option TypedSource.IdMap :=
  if s1.globals.size ≤ g0 then none else
  let keys : Std.HashMap String String := (Array.range' g0 (s1.globals.size - g0)).foldl
    (init := {}) fun m i => m.insert (linkKey false i) (s1.globals[i]?.map (·.symbol) |>.getD "")
  some { comp := id, enum := id, glob := fun k => keys.getD k k }

/-- The expression `r` that `typedOnly` typed from the state `s0` to the
state `s1`, and the source-only storage with what it made
(`TypedSource.SourceOnly`): the composites and enumerations, renumbered
from `TypedSource.sourceIdBase` on (in `r` and in what is kept), the string
literals, objects with static storage and functions, and the automatic
objects of the current function. With no `r`, what was typed is kept
for the constant expressions and written parts typed since `s0` (those of
a type name typing does not type again, `compoundAsList?`, #508). -/
def State.keepSourceOnly (s0 s1 : State) (r : Option AExpr)
    (t0 : Nat := s0.typeofOperands.size) (c0 : Nat := s0.constExprs.size)
    (w0 : Nat := s0.writtenParts.size) :
    Option AExpr × TypedSource.SourceOnly × Array (Option AExpr) × Array TypedSource.ConstExpr ×
      Array TypedSource.WrittenPart :=
  -- The `typeof` operands, the constant expressions and the written parts
  -- typed since `s0` (from `t0`, `c0` and `w0` on), kept with `r`.
  let typeofs := s1.typeofOperands.extract t0 s1.typeofOperands.size
  let consts := s1.constExprs.extract c0 s1.constExprs.size
  let parts := s1.writtenParts.extract w0 s1.writtenParts.size
  let so := s1.sourceOnly
  let (nc0, nc1, ne0, ne1) := (s0.composites.size, s1.composites.size, s0.enums.size, s1.enums.size)
  let l0 := (s0.fn.map (·.locals.size)).getD 0
  let ls := match s1.fn with
    | some c => c.locals.extract l0 c.locals.size
    | none => #[]
  if nc1 == nc0 && ne1 == ne0 && s1.strings.size == s0.strings.size && s1.globals.size == s0.globals.size
      && s1.functions.size == s0.functions.size && ls.isEmpty then (r, so, typeofs, consts, parts) else
  let cb := TypedSource.sourceIdBase + so.composites.size
  let eb := TypedSource.sourceIdBase + so.enums.size
  -- (And the objects with static storage it moves, by their symbols:
  -- `State.movedGlobals`.)
  let m : TypedSource.IdMap :=
    { comp := fun id => if nc0 ≤ id && id < nc1 then cb + (id - nc0) else id,
      enum := fun id => if ne0 ≤ id && id < ne1 then eb + (id - ne0) else id,
      glob := ((State.movedGlobals s0.globals.size s1).map (·.glob)).getD id }
  -- What was kept inside `r` since `s0` may name them too.
  let old := s0.sourceOnly
  let mapFrom {β} (a : Array β) (k : Nat) (f : β → β) : Array β := a.extract 0 k ++ (a.extract k a.size).map f
  let so : TypedSource.SourceOnly :=
    { composites := mapFrom so.composites old.composites.size m.composite, enums := so.enums,
      strings := so.strings, globals := mapFrom so.globals old.globals.size m.globalVar,
      globalInits := mapFrom so.globalInits old.globalInits.size (·.map m.staticObjInit),
      functions := mapFrom so.functions old.functions.size m.functionDecl,
      locals := mapFrom so.locals old.locals.size m.localVar }
  let so : TypedSource.SourceOnly :=
    { composites := so.composites ++ (s1.composites.extract nc0 nc1).map m.composite,
      enums := so.enums ++ s1.enums.extract ne0 ne1,
      strings := so.strings ++ s1.strings.extract s0.strings.size s1.strings.size,
      globals := so.globals ++ (s1.globals.extract s0.globals.size s1.globals.size).map m.globalVar,
      globalInits := so.globalInits ++ (Array.range' s0.globals.size (s1.globals.size - s0.globals.size)).map
        fun i => (s1.typedInits[i]?).map m.staticObjInit,
      functions := so.functions ++ (s1.functions.extract s0.functions.size s1.functions.size).map m.functionDecl,
      -- (With the addresses taken: all inside `r`, which declares them.)
      locals := so.locals ++ ls.map fun v =>
        m.localVar (if s1.addrTaken.contains v.name then { v with notRegisterable := true } else v) }
  (r.map m.expr, so, typeofs.map (·.map m.expr), consts.map m.constExpr, parts.map (·.mapExpr m.expr m.qt))

/-- `s0` with the numbers of the generated names of the later state `s1`
(`State.localNames`, `fileLocalNames`, `ownedNames`): those that typing
code checked but not evaluated drew (`typedOnly`), in roles of their own
(`sN`), which a rollback keeps, so that each is drawn once. -/
def State.withNamesOf (s0 s1 : State) : State :=
  { s0 with localNames := s1.localNames, fileLocalNames := s1.fileLocalNames, ownedNames := s1.ownedNames }

/-- `x`'s result, an expression typed and checked, but not evaluated,
whose objects are not part of the program (and what else `x` gives), with the state then restored
as `checkOnly` restores it (but for the diagnostics). What typing made for
it is kept in the source-only storage (`State.keepSourceOnly`), and its
generated names are typing's own (`freshName`), so that the expression
refers to entries that exist and to no part of the program. The rollback
undoes declarations too, so this is only for an operand that declares
nothing (the payload string of `__builtin_nan`): a tag or an enumerator
declared in an operand that is not evaluated is in scope after it all the
same (C17 6.2.1p4, p7), so such an operand (a generic selection's other
associations, the operand of `__builtin_constant_p` or `sizeof`) is typed
in place, and lowering drops it (`dropped`; #344). The result of `x` may
be no expression (the arguments of an attribute typed in one scope keep
theirs as written parts themselves, `keepAttrArgs`); `typedOnlyWith` is
for one that is. -/
def typedOnlyCore (x : ElabM (Option AExpr × β)) : ElabM (Option AExpr × β) := do
  let s ← get
  let (t0, c0, w0) := (s.typeofOperands.size, s.constExprs.size, s.writtenParts.size)
  -- The state to go back to holds no `typeof` operands, constant
  -- expressions or written parts, which `x` only adds to: adding one then
  -- does not copy all those kept before (the ones from `t0`, `c0` and
  -- `w0` on are those of `x`).
  let s := { s with typeofOperands := #[], constExprs := #[], writtenParts := #[] }
  modify fun st => { st with sourceDepth := st.sourceDepth + 1 }
  -- The state `s1` that `x` left, taken out of the state (so that what is
  -- kept is not copied), with `s` restored as `checkOnly` restores it.
  let back (s1 : State) (typeofs : Array (Option AExpr)) (consts : Array TypedSource.ConstExpr)
      (parts : Array TypedSource.WrittenPart) : State :=
    let (ts, cs, ws) := (s1.typeofOperands, s1.constExprs, s1.writtenParts)
    let s1 := { s1 with typeofOperands := #[], constExprs := #[], writtenParts := #[] }
    { (s.withDiagnosticsOf s1).withNamesOf s1 with
      typeofOperands := ts.shrink t0 ++ typeofs, constExprs := cs.shrink c0 ++ consts,
      writtenParts := ws.shrink w0 ++ parts }
  try
    let (r, b) ← x
    let s1 ← modifyGet fun st => (st, { st with typeofOperands := #[], constExprs := #[], writtenParts := #[] })
    let (r', so, typeofs, consts, parts) := s.keepSourceOnly s1 r t0 c0 w0
    let r := r'.orElse fun _ => r
    -- The `typeof` operands, constant expressions and written parts in
    -- `r` are kept, as `r` is.
    set { back s1 typeofs consts parts with sourceOnly := so }
    return (r, b)
  catch e =>
    let s1 ← modifyGet fun st => (st, { st with typeofOperands := #[], constExprs := #[], writtenParts := #[] })
    set (back s1 #[] #[] #[])
    throw e

/-- `typedOnlyCore` with an expression as its result. -/
def typedOnlyWith (x : ElabM (AExpr × β)) : ElabM (AExpr × β) := do
  let (r', r, b) ← typedOnlyCore do
    let (r, b) ← x
    return (some r, r, b)
  return (r'.getD r, b)

/-- `typedOnlyWith` of an expression alone. -/
def typedOnly (x : ElabM AExpr) : ElabM AExpr :=
  return (← typedOnlyWith (return (← x, ()))).1

/-- Run `x` with `enter` applied to the state, and `leave` applied after it,
whether it succeeds or fails. -/
def whileDefining (enter leave : State → State) (x : ElabM α) : ElabM α := do
  modify enter
  try
    let r ← x
    modify leave
    return r
  catch e =>
    modify leave
    throw e

/-- The count `State.vmSizeExprs` now, read by a call that is not inlined:
the compiler moves a projection `(← get).vmSizeExprs` to where it is used,
after the action in between, keeping the whole state alive meanwhile, so
that each change the action makes to an array the state holds copies it
(`keepWritten`: quadratic time in the written parts of a translation
unit with many `sizeof` type names, #524). -/
@[noinline] def vmSizeCount : ElabM Nat := return (← get).vmSizeExprs

@[inline] def target : ElabM Target := return (← get).target
@[inline] def dialect : ElabM Dialect := return (← get).dialect
@[inline] def isC23 : ElabM Bool := return (← get).dialect.std == .c23
@[inline] def isGnu : ElabM Bool := return (← get).dialect.gnu

/-- Record the use of the global or function whose key (`linkKey`) is `k`
(`noteUse`). -/
def noteUseKey (k : String) : ElabM Unit :=
  -- (Unchanged when already there: a set a snapshot shares is then not
  -- copied.)
  modify fun s => if s.extUses.contains k then s else { s with extUses := s.extUses.insert k }

/-- Record that an identifier denoting global `idx` (or function `idx`) is
used (`State.extUses`). Whether it has external linkage is decided at the
end of the translation unit, from its final declaration. -/
def noteUse (isFunction : Bool) (idx : Nat) : ElabM Unit :=
  noteUseKey (linkKey isFunction idx)

/-- Add the uses `u` (`State.extUses`). -/
def mergeUses (u : Std.HashSet String) : ElabM Unit :=
  if u.isEmpty then pure () else
  modify fun s => { s with extUses := u.fold (·.insert ·) s.extUses }

/-- `x`, and the uses (`State.extUses`) it recorded, which are not added:
`x` runs with none recorded, so that what it records is its own, however
many were recorded before (none is copied). When `x` throws, they are added
before the error goes on. -/
def usesRegion (x : ElabM α) : ElabM (α × Std.HashSet String) := do
  let u0 := (← get).extUses
  modify fun s => { s with extUses := {} }
  let r ← tryCatch x fun e => do
    let u := (← get).extUses
    modify fun s => { s with extUses := u0 }
    mergeUses u
    throw e
  let u := (← get).extUses
  modify fun s => { s with extUses := u0 }
  return (r, u)

/-- `x`, and whether to take back the uses (`State.extUses`) it recorded,
decided from its result by `exempt`: an operand that C11 6.9p5 (C23
6.9.1p5) does not count as a use. Uses recorded before `x` are kept. -/
def exemptUses (x : ElabM α) (exempt : α → ElabM Bool) : ElabM α := do
  let (r, u) ← usesRegion x
  if !(← exempt r) then mergeUses u
  return r

/-- Whether the token at `p` lies in the region of tokens from `a` to `b`,
in the order of the translation unit (`Ast.SectionIndex.key`: in one file,
by their offsets in its text), so by token occurrence: a `#line` that maps
a later token to the presumed position of an earlier one does not put it
in the earlier one's region. -/
def _root_.LeanCFrontend.SrcPos.within (x : Ast.SectionIndex) (p a b : SrcPos) : Bool :=
  if a.file == p.file && p.file == b.file then a.offset ≤ p.offset && p.offset ≤ b.offset
  else x.le a p && x.le p b

/-- Whether a GNU extension that ISO C makes a constraint violation (a GCC
pedantic error) is accepted at `pos`: in a GNU dialect, under
`__extension__`, or in a system header, as GCC accepts it. -/
def gnuOk (pos : SrcPos) : ElabM Bool := do
  let s ← get
  return s.dialect.gnu || s.systemFiles.contains pos.file ||
    s.extRegions.any fun (a, b) => pos.within s.order a b

/-- Whether a C11 feature that GCC accepts in C99 as an extension (an
anonymous structure or union member, the redefinition of a typedef; C11
6.7.2.1p13, 6.7p3) is accepted at `pos`: in C11 and later, and in `c99`
where GCC's `-pedantic` would not diagnose it (`gnuOk`). -/
def c11Ok (pos : SrcPos) : ElabM Bool := do
  if (← get).dialect.hasC11 then return true
  gnuOk pos

/-! ## Scopes -/

/-- Open a scope of kind `k`, in the block whose last token is `block - 1`
(`Scope.blockLast`), or with none, in the enclosing scope's block. -/
def pushScope (k : ScopeKind) (block : Nat := 0) : ElabM Unit :=
  modify fun s =>
    let blockLast := if block != 0 then block else (s.scopes.back?.map (·.blockLast)).getD 0
    { s with scopes := s.scopes.push { kind := k, blockLast } }

/-- Close scopes until `n` remain (at least file scope), removing their
bindings. -/
def popScopesTo (n : Nat) : ElabM Unit := modify fun s => Id.run do
  let mut s := s
  while s.scopes.size > max n 1 do
    let d := s.scopes.size - 1
    let sc := s.scopes.back!
    -- The maps are taken out of the state while the scope's names are
    -- unbound, so that each is updated in place, not the state for each
    -- name (#309, #539).
    let mut ord := s.ordinary
    let mut tags := s.tags
    let mut ds := s.deprecations
    s := { s with scopes := s.scopes.pop, ordinary := {}, tags := {}, deprecations := {} }
    -- The deprecations of what the scope bound go with it: a local's
    -- unique name is unique within a function only (`uniqueLocal`).
    -- (Nothing to forget when no local is deprecated.)
    let deps := !ds.locals.isEmpty || !ds.byScope.isEmpty
    for name in sc.ordinaryNames do
      if deps then
        let locals := match ord.findAt? d name with
          | some (.local u _) => ds.locals.erase u
          | _ => ds.locals
        ds := { ds with byScope := ds.byScope.erase (name, d), locals }
      ord := ord.unbind d name
    for name in sc.tagNames do
      tags := tags.unbind d name
    s := { s with ordinary := ord, tags, deprecations := ds }
  return s

def popScope : ElabM Unit := do
  popScopesTo ((← get).scopes.size - 1)

/-- Run `x` in a new scope of kind `k` (`pushScope`: in the block whose
last token is `block - 1`, or with 0, in the enclosing scope's block). -/
def withScope (k : ScopeKind) (x : ElabM α) (block : Nat := 0) : ElabM α := do
  pushScope k block
  let n := (← get).scopes.size
  try
    let r ← x
    popScopesTo (n - 1)
    return r
  catch e =>
    popScopesTo (n - 1)
    throw e

@[inline] def atFileScope : ElabM Bool := return (← get).scopes.size == 1

/-- Whether some open scope is a block: what is declared now is inside a
function body. -/
def inFunctionScope : ElabM Bool := return (← get).scopes.any (·.kind == .block)

@[inline] def currentScopeKind : ElabM ScopeKind := do
  let s ← get
  return (s.scopes.back?.map (·.kind)).getD .file

@[inline] def lookupOrdinary (name : String) : ElabM (Option OrdBinding) :=
  return (← get).ordinary.find? name

/-- The binding of `name` in the innermost scope only. -/
@[inline] def lookupOrdinaryHere (name : String) : ElabM (Option OrdBinding) := do
  let s ← get
  return s.ordinary.findAt? (s.scopes.size - 1) name

/-- The declaration with linkage of `name` that a declaration of `name`
with linkage made here refers to, and whether no declaration of `name`
with linkage is visible. When the visible declaration of `name` has
linkage, it is that one, whose linkage an `extern` declaration takes
(C11 6.2.2p4). Otherwise (none is visible, or the visible one has none: an
object without linkage, a typedef name or an enumeration constant), the
new declaration has external linkage (6.2.2p4, 6.2.2p5), and denotes the
entity of every other declaration of `name` with external linkage
(6.2.2p2), visible or not: the one recorded in `State.linked`, such as a
file-scope object that a local object hides. A block-scope `static`
object has no linkage, so it does not count. -/
def linkedDecl (name : String) : ElabM (Option OrdBinding × Bool) := do
  let st ← get
  match ← lookupOrdinary name with
  | some b@(.global idx) =>
    if (st.globals[idx]?.map (·.linkage)) == some .none then return (st.linked[name]?, true)
    return (some b, false)
  | some b@(.function _) => return (some b, false)
  | _ => return (st.linked[name]?, true)

/-- The type of the declaration with linkage `b` of `name` that the scope
at `depth` records (`Scope.linkedTypes`), if any. -/
def State.linkedTypeAt? (s : State) (depth : Nat) (name : String) (b : OrdBinding) : Option QualType :=
  match s.scopes[depth]?.bind (·.linkedTypes[name]?) with
  | some (b', t) => if b' == b then some t else none
  | none => none

/-- The type of the declaration with linkage `b` that `name` denotes in
the scope that binds it visibly (`Scope.linkedTypes`), if recorded. -/
def visibleLinkedType? (name : String) (b : OrdBinding) : ElabM (Option QualType) := do
  let s ← get
  let some (d, b') := s.ordinary.findDepth? name | return none
  if b' != b then return none
  return s.linkedTypeAt? d name b



/-- Record `t` as the type of the declaration with linkage `b` of `name`
in the scope at `depth` (`Scope.linkedTypes`). -/
def setLinkedTypeIn (depth : Nat) (name : String) (b : OrdBinding) (t : QualType) : ElabM Unit :=
  modify fun s => { s with scopes := s.scopes.modify depth fun sc =>
    { sc with linkedTypes := sc.linkedTypes.insert name (b, t) } }

/-- Record `t` as the type of the declaration with linkage `b` of `name`
in the innermost scope (`Scope.linkedTypes`). -/
def setLinkedType (name : String) (b : OrdBinding) (t : QualType) : ElabM Unit := do
  setLinkedTypeIn ((← get).scopes.size - 1) name b t

/-- The alignment of the value of a call of the function `idx` that
`name` denotes, as the scope that binds it visibly records it
(`Scope.resultAligns`): `none` when it is not known or `name` does not
denote that function there. -/
def visibleResultAlign? (name : String) (idx : Nat) : ElabM (Option Nat) := do
  let s ← get
  let some (d, .function idx') := s.ordinary.findDepth? name | return none
  if idx' != idx then return none
  return (s.scopes[d]?.bind (·.resultAligns[name]?)).join

/-- Record `a` as the alignment of the value of a call of the function
that the declaration of `name` in the innermost scope declares
(`Scope.resultAligns`). -/
def setResultAlign (name : String) (a : Option Nat) : ElabM Unit :=
  modify fun s => { s with scopes := s.scopes.modify (s.scopes.size - 1) fun sc =>
    { sc with resultAligns := sc.resultAligns.insert name a } }

/-- The depth of the scope an implicit declaration binds its identifier
in (`State.implicitLast`): the innermost one that is not a function
prototype scope (a block, or the file scope for a call in a type there,
`__typeof__(f()) x;`). -/
def implicitDepth : ElabM Nat := do
  let s ← get
  let mut d := s.scopes.size - 1
  while d > 0 && (s.scopes[d]?.map (·.kind)) == some .prototype do d := d - 1
  return d

/-- Bind `name` in the scope at `depth`. -/
def bindOrdinaryIn (depth : Nat) (name : String) (b : OrdBinding) : ElabM Unit :=
  modify fun s =>
    let (m, fresh) := s.ordinary.bind depth name b
    let s := { s with ordinary := m }
    -- The declaration being elaborated binds its name: what it declares is
    -- deprecated from here, before its initialiser (`State.pendingDeprecation`).
    let s := match s.pendingDeprecation with
      | some (n, pos, dep) =>
        if n == name then { s.noteDeprecation name depth b pos dep with pendingDeprecation := none }
        else s
      | none => s
    if fresh then { s with scopes := s.scopes.modify depth fun sc =>
      { sc with ordinaryNames := sc.ordinaryNames.push name } }
    else s

@[inline] def bindOrdinary (name : String) (b : OrdBinding) : ElabM Unit := do
  bindOrdinaryIn ((← get).scopes.size - 1) name b

def bindOrdinaryAtFile (name : String) (b : OrdBinding) : ElabM Unit :=
  bindOrdinaryIn 0 name b

/-- The ordinary and tag bindings made in the innermost scope. -/
def innermostBindings : ElabM (Array (String × OrdBinding) × Array (String × TagBinding)) := do
  let s ← get
  let d := s.scopes.size - 1
  let some sc := s.scopes.back? | return (#[], #[])
  let ords := sc.ordinaryNames.filterMap fun n => (s.ordinary.findAt? d n).map (n, ·)
  let tags := sc.tagNames.filterMap fun n => (s.tags.findAt? d n).map (n, ·)
  return (ords, tags)

def lookupTag (name : String) : ElabM (Option TagBinding) :=
  return (← get).tags.find? name

def lookupTagHere (name : String) : ElabM (Option TagBinding) := do
  let s ← get
  return s.tags.findAt? (s.scopes.size - 1) name

def bindTag (name : String) (b : TagBinding) : ElabM Unit := modify fun s =>
  let d := s.scopes.size - 1
  let (m, fresh) := s.tags.bind d name b
  let s := { s with tags := m }
  if fresh then { s with scopes := s.scopes.modify d fun sc =>
    { sc with tagNames := sc.tagNames.push name } }
  else s

/-- What lowering reads from the program, for the typed expressions that
typing lowers itself (`TypedSource.Expr.toAst`): the composite table. -/
def State.lowerCtx (s : State) : TypedSource.LowerCtx :=
  { composites := s.composites, target := s.target, enums := s.enums }

/-- The key of a role among the generated names (`State.localNames`,
`State.ownedNames`): its base, and whether it is in code checked but not
evaluated (`sourceDepth`), numbered apart (`sN`). -/
def nameRole (source : Bool) (base : String) : String :=
  if source then base ++ "\x00s" else base

/-- The next number of the role `key` in the counters `m`, and `m` with
it drawn. -/
def drawName (m : Std.HashMap String Nat) (key : String) : Nat × Std.HashMap String Nat :=
  let n := m.getD key 0
  (n, m.insert key (n + 1))

/-- A fresh number for an automatic object or a temporary of the role
`base` (its name's base), numbered within the function definition being
elaborated (`State.definition`) and the role (issue #405): `N`, or `sN`
inside an expression checked but not evaluated (`typedOnly`, whose
rollback keeps the numbers drawn, `State.withNamesOf`). Outside every
definition (a prototype scope), `fN` (`sfN`), numbered for the unit. So
an object's name depends only on the objects of its role before it in its
function. -/
def freshLocalSlot (base : String) : ElabM String := do
  let s ← get
  let src := s.sourceDepth > 0
  let pre := if src then "s" else ""
  match s.definition with
  | some _ =>
    let (n, m) := drawName s.localNames (nameRole src base)
    set { s with localNames := m }
    return s!"{pre}{n}"
  | none =>
    let (n, m) := drawName s.fileLocalNames (nameRole src base)
    set { s with fileLocalNames := m }
    return s!"{pre}f{n}"

/-- A fresh name containing a `.`, which no C identifier contains, for an
automatic object of the role `base`: `base.N` (`freshLocalSlot`). -/
def freshName (base : String) : ElabM String := do
  return s!"{base}.{← freshLocalSlot base}"

/-- The owner that a function definition or a file-scope declarator of
`name` is, of the generated symbols made in it (`freshOwned`), and the
state with it counted: the `k`th definition of `name` (a function
definition, or a declarator with an initializer) is `name`, and
`name.defk` from the second on (a `gnu_inline` definition and the
function's later one); the `k`th other declarator of `name` (a prototype,
an `extern` declaration, a tentative definition) is `name.declk`. So
adding a string to one of them changes the symbols of no other, and the
owners of two differ (the part after the name has no digit first). -/
def State.owner (st : State) (name : String) (definition : Bool) : String × State :=
  let (k, m) := drawName st.ownerUses (name ++ (if definition then "\x00def" else "\x00decl"))
  let o := if definition then (if k == 0 then name else s!"{name}.def{k}") else s!"{name}.decl{k}"
  (o, { st with ownerUses := m })

/-- The owner of the generated symbols made here (`freshOwned`): the
function definition being elaborated, or else the file-scope declarator
(`State.owner`). -/
def nameOwner : ElabM (Option String) := do
  let s ← get
  return ((s.definition.map (·.1)).filter (!·.isEmpty)).orElse fun _ => s.declOwner

/-- A fresh symbol, containing a `.`, for a string literal (`.str`), a
lifted block-scope static object (its name) or a file-scope compound
literal (`__compound_literal`), the role `base`: qualified by its owner
(`nameOwner`), the function definition or the file-scope declaration it
is made in, and numbered within the owner and the role (issue #405),
`base.owner.N` (`base.owner.sN` inside an expression checked but not
evaluated, `typedOnly`), or `base.N` without an owner. The base has no
`.`, nor the owner's name, and the number and the owner's kind
(`State.owner`) are told apart, so two of these differ, and no C
identifier has a `.`; a symbol of the
program that has the name all the same (an `asm` label) is resolved at
the end of the unit (`Symbols`). -/
def freshOwned (base : String) : ElabM String := do
  let owner ← nameOwner
  let s ← get
  let src := s.sourceDepth > 0
  let key := (owner.getD "") ++ "\x00" ++ nameRole src base
  let (n, m) := drawName s.ownedNames key
  set { s with ownedNames := m }
  let num := if src then s!"s{n}" else toString n
  return match owner with
    | some o => s!"{base}.{o}.{num}"
    | none => s!"{base}.{num}"

/-- The id of a fresh temporary of kind `k` that lowering makes and names
(`TypedSource.TempId`): its number in the role of its name
(`freshLocalSlot` of the kind's base, which the objects the source names
so share, `uniqueLocal`), which lowering names it with, and the place of
its function definition among the unit's (0 outside one), which makes the
id one temporary of the unit. -/
def freshTemp (k : TypedSource.TempKind) : ElabM String := do
  let slot ← freshLocalSlot k.base
  let d := ((← get).definition.map (·.2)).getD 0
  return TypedSource.TempId.key k slot d

/-- `s`, about to change the entry of `sym` in `symbols`: inside an operand
that `discarded` discards, with whether `symbols` had it before the
operand, unless an earlier change recorded it (`State.symbolsBefore`). -/
def State.noteSymbol (s : State) (sym : String) : State :=
  match s.symbolsBefore with
  | some m => if m.contains sym then s
    else { s with symbolsBefore := some (m.insert sym (s.symbols.contains sym)) }
  | none => s

/-- `s`, about to set the entry of `name` in `linked` to an object: inside
an operand that `discarded` discards, with `name` recorded
(`State.linkedObjects`). -/
def State.noteLinked (s : State) (name : String) : State :=
  match s.linkedObjects with
  | some ns => { s with linkedObjects := some (ns.push name) }
  | none => s

/-- Record the owner of a new symbol, unless it has one: a generated symbol
never hides the user entity whose assembler name it is. -/
def addSymbol (sym : String) (o : SymOwner) : ElabM Unit :=
  modify fun s => if s.symbols.contains sym then s else
    let s := s.noteSymbol sym
    { s with symbols := s.symbols.insert sym o }

/-! ## Function context -/

@[inline] def getFn : ElabM (Option FnCtx) := return (← get).fn

/-- The number of automatic objects of the current function now (0 outside
one), read by a call that is not inlined, as `vmSizeCount` is: from a
`c ← getFn`, the compiler moves `c.locals.size` to where it is used, after
the action in between, keeping `c`'s locals and unique names
(`FnLocals`) alive meanwhile, so that each object the action declares
copies them (`Elab.initList`: time quadratic in the objects of a
function whose aggregate initialisers declare objects in statement
expressions, #370). -/
@[noinline] def localCount : ElabM Nat := return ((← get).fn.map (·.locals.size)).getD 0

def modifyFn (f : FnCtx → FnCtx) : ElabM Unit :=
  modify fun s => { s with fn := s.fn.map f }

/-- A unique name, within the current function, for an object declared as
`base`: `base` itself if unused, else `base.N` (`freshName`, numbered in
the function and the role `base`). -/
def uniqueLocal (base : String) : ElabM String := do
  let some c ← getFn | freshName base
  let mut n := if base.isEmpty then "__obj" else base
  -- (Inside `typedOnly`, always: the rollback forgets the names used.)
  -- A parameter of an open prototype scope keeps its C name
  -- (`ProtoParams`), which an object declared in a later parameter's
  -- declarator (in a statement expression) may not take.
  let s ← get
  if c.usedNames.contains n || s.sourceDepth > 0 || s.protoParams.any (·.declared.contains n) then
    n ← freshName n
  modifyFn fun c => { c with usedNames := c.usedNames.insert n }
  return n

/-- Record a new automatic object of the current function, in the innermost
block when `inBlock` (not a variable length array object): its declaration,
which the node or statement that makes the object holds
(`TypedSource.LocalDecl`), numbered in the order objects are made. -/
def addLocal (v : LocalVar) (inBlock : Bool := true) : ElabM TypedSource.LocalDecl := do
  let s ← get
  let index := (s.fn.map (·.locals.size)).getD 0
  let d : TypedSource.LocalDecl := { var := v, index, inBlock }
  modifyFn fun c =>
    let listed := inBlock && !c.blocks.isEmpty
    { c with locals := c.locals.push v,
             owners := c.owners.push (if listed then c.scopeIds.back?.getD 0 else 0),
             blocks := if !listed then c.blocks else c.blocks.modify (c.blocks.size - 1) (·.push d) }
  return d

/-- The local `d` (`addLocal`), declared with the incomplete type of an
array of unknown size, with the type `t` and alignment `align` that its
initialiser, typed since, completes it to (C11 6.7.9p22). It is in the
innermost block, if any lists it. -/
def completeLocal (d : TypedSource.LocalDecl) (t : QualType) (align : Nat) :
    ElabM TypedSource.LocalDecl := do
  let v := { d.var with type := t, align }
  modifyFn fun c =>
    { c with locals := c.locals.modify d.index fun _ => v,
             blocks := c.blocks.modify (c.blocks.size - 1)
               (·.map fun e => if e.index == d.index then { e with var := v } else e) }
  return { d with var := v }

/-- Declare the objects `ds` (their declarations) of code that typing drops
(`TypedSource.Stmt.declare`): a constant expression, an unevaluated
`typeof` operand, an overridden initialiser. The AST lists them all the
same, each where typing made it: at the end of its scope (when the
tree keeps that scope: it is still open), otherwise at the end of the
body, in the function's list only (`LocalDecl.inBlock`). Each is declared
there unless the tree holds it after all (`Elab.closeScope`: a value
that an override replaces in part of a range is still the rest's). -/
def declareDropped (ds : Array TypedSource.LocalDecl) : ElabM Unit := do
  if ds.isEmpty then return
  modifyFn fun c => ds.foldl (init := c) fun c d =>
    -- Only the function's objects: typing an operand that is not
    -- evaluated may keep nothing it made (`typedOnly`,
    -- `State.withDiagnosticsOf`).
    if c.droppedIdx.contains d.index || (c.locals[d.index]?.map (·.name)) != some d.name then c else
    let o := c.owners[d.index]?.getD 0
    let (k, d) := if o != 0 && c.scopeIds.contains o then (o, d) else (0, { d with inBlock := false })
    -- (`alter`, so that the scope's array is not shared with the map while
    -- it is pushed to: copied, n objects dropped in one scope took time
    -- quadratic in n, #380.)
    { c with droppedIdx := c.droppedIdx.insert d.index, dropped := c.dropped.alter k fun ds => some ((ds.getD #[]).push d) }

/-- The declarations of `ds` (`declareDropped`) that the statements `ss`
and the value `v` do not hold, as `declare` statements. -/
def droppedDeclares (ds : Array TypedSource.LocalDecl) (ss : Array TypedSource.Stmt)
    (v : Option TypedSource.Expr) : Array TypedSource.Stmt :=
  if ds.isEmpty then #[] else
  let c := ss.foldl (TypedSource.Stmt.collect 0) {}
  let c := match v with
    | some v => TypedSource.Expr.collect 0 c v
    | none => c
  ds.filterMap fun d => if (c.decl? d.index).isSome then none else some (.declare d)

/-- `declareDropped`, of the objects of a typed expression typing drops. -/
def dropped (e : TypedSource.Expr) : ElabM Unit := do
  if (← get).fn.isNone then return
  declareDropped e.decls

/-- Keep the part `p` of a declaration or type name as written, which the
AST does not hold (`State.writtenParts`, `TypedSource.WrittenPart`). -/
def keepWritten (p : TypedSource.WrittenPart) : ElabM Unit :=
  modify fun s => { s with writtenParts := s.writtenParts.push p }

/-- Keep the argument `e` as written of the builtin call being typed,
which typing folds into the call (`State.foldedArgs`, `withFoldedArgs`). -/
def keepFoldedArg (e : TypedSource.Expr) : ElabM Unit :=
  modify fun s => { s with foldedArgs := s.foldedArgs.push e }

/-- `x`, the typing of a builtin call, with the arguments it folded
(`keepFoldedArg`) kept around its result, in source order
(`TypedSource.ExprNode.foldedArgs`, #508); the result itself when it
folded none, or when there is none. -/
def withFoldedArgs (x : ElabM (Option TypedSource.Expr)) : ElabM (Option TypedSource.Expr) := do
  let saved := (← get).foldedArgs
  modify fun s => { s with foldedArgs := #[] }
  let r ← tryCatch x fun e => do
    modify fun s => { s with foldedArgs := saved }
    throw e
  let as := (← get).foldedArgs
  modify fun s => { s with foldedArgs := saved }
  match r with
  | some r =>
    if as.isEmpty then return some r
    -- (Typed in the order typing reads them, which is not always theirs.)
    let as := as.qsort fun a b => a.span.first < b.span.first
    return some (.mk (.foldedArgs as r) r.ty r.cat r.loc r.span)
  | none => return none

/-- What `State.discarding` reads of the state before the code it
discards. -/
structure DiscardBase where
  strings : Nat
  globals : Nat
  sourceDepth : Nat
  /-- The size of `vaArgPackUses`, which code only pushes to. -/
  vaArgPackUses : Nat
  /-- The function's `FnCtx.hasVM` and `FnCtx.funcName`. -/
  fnFlags : Option (Bool × Option String)
  /-- The symbols, or `none` where the state after records which the
  code changed (`State.symbolsBefore`). -/
  symbols : Option (Std.HashMap String SymOwner)

/-- What `State.discarding` reads of `s`. -/
def State.discardBase (s : State) : DiscardBase :=
  { strings := s.strings.size, globals := s.globals.size, sourceDepth := s.sourceDepth,
    vaArgPackUses := s.vaArgPackUses.size, fnFlags := s.fn.map fun c => (c.hasVM, c.funcName),
    symbols := some s.symbols }

/-- The record of an enclosing operand (`outer`, `State.symbolsBefore`)
after an inner one recorded `inner`: a symbol the enclosing one changed
before keeps its record, and another has the inner one's (the symbols
were then as before the enclosing operand). The smaller record is added
to the larger, so that nested operands cost time in what they record, not
in their depth times it (the record is only looked up, never iterated). -/
def mergeSymbolsBefore (outer inner : Option (Std.HashMap String Bool)) :
    Option (Std.HashMap String Bool) :=
  match outer, inner with
  | some o, some i =>
    if i.size ≤ o.size then some (i.fold (init := o) fun o k b => if o.contains k then o else o.insert k b)
    else some (o.fold (init := i) fun i k b => i.insert k b)
  | o, _ => o

/-- The record of an enclosing operand (`outer`, `State.linkedObjects`)
after an inner one recorded `inner`: both, the smaller added to the larger
(as `mergeSymbolsBefore`). -/
def mergeLinkedObjects (outer inner : Option (Array String)) : Option (Array String) :=
  match outer, inner with
  | some o, some i => some (if i.size ≤ o.size then o ++ i else i ++ o)
  | o, _ => o

/-- `m` without the keys `lo` to `hi`. -/
def eraseKeys {β} (m : Std.HashMap Nat β) (lo hi : Nat) : Std.HashMap Nat β := Id.run do
  let mut m := m
  for i in [lo:hi+1] do
    m := m.erase i
  return m

/-- `m` without the elements `lo` to `hi`. -/
def eraseElems (m : Std.HashSet Nat) (lo hi : Nat) : Std.HashSet Nat := Id.run do
  let mut m := m
  for i in [lo:hi+1] do
    m := m.erase i
  return m

/-- The state `s1` that typing code that is checked but not evaluated
(`typedInPlace`) reached from `s0`, with `fresh` names its own
(`sourceDepth`), less what is part of the program only to be run or
emitted: it keeps the scope effects (the tags, enumerators and members
declared, the functions declared, the labels, the redeclarations, the
diagnostics) and moves the string literals and the objects with static
storage it made, with their initialisers, to the source-only storage
(`TypedSource.SourceOnly`), where the typed tree, which keeps the code,
finds them; no object the program keeps refers to them, as their scopes
ended in that code (a block-scope `static` or `extern` object in a
statement expression) or they have none (a compound literal). The flags
for code generation that the code set are those of `s0`: a variable length
array in it (`FnCtx.hasVM`), a use of `__builtin_va_arg_pack`
(`vaArgPackUses`), the string of `__func__` (`FnCtx.funcName`, made again
by a later use).

`s0` is what this reads of the state before the code (`DiscardBase`): not
the state itself, whose tables would otherwise be shared while the code
updates them, and so copied at the first update (#397). -/
def State.discarding (s0 : DiscardBase) (s1 : State) : State :=
  let n0 := s0.strings
  let g0 := s0.globals
  let flags (fn : Option FnCtx) : Option FnCtx := match s0.fnFlags, fn with
    | some (hasVM, funcName), some c1 => some { c1 with hasVM, funcName }
    | _, f => f
  let vapBefore (vap : Array (String × String × SrcPos)) : Array (String × String × SrcPos) :=
    if vap.size == s0.vaArgPackUses then vap else vap.shrink s0.vaArgPackUses
  if s1.strings.size ≤ n0 && s1.globals.size ≤ g0 then
    { s1 with sourceDepth := s0.sourceDepth, fn := flags s1.fn, vaArgPackUses := vapBefore s1.vaArgPackUses }
  else
  -- The tables this changes, taken out of `s1`, so that each is changed in
  -- place: only where the code changed it, not copied (#408).
  let strings := s1.strings
  let globals := s1.globals
  let symbols := s1.symbols
  let so := s1.sourceOnly
  let typedInits := s1.typedInits
  let linked := s1.linked
  let linkedObjects := s1.linkedObjects
  let constants := s1.constants
  let asmLabeled := s1.asmLabeledGlobals
  let commonSeen := s1.commonSeen
  let nocommonSeen := s1.nocommonSeen
  let fn := s1.fn
  let vap := s1.vaArgPackUses
  let s := { s1 with sourceDepth := s0.sourceDepth, strings := #[], globals := #[], symbols := {},
                     sourceOnly := {}, typedInits := {}, linked := {}, linkedObjects := none, constants := {},
                     asmLabeledGlobals := {}, commonSeen := {}, nocommonSeen := {}, fn := none,
                     vaArgPackUses := #[] }
  let movedS := strings.extract n0 strings.size
  let movedG := globals.extract g0 globals.size
  let (soStrings, soGlobals, soInits) := (so.strings, so.globals, so.globalInits)
  let so := { so with strings := #[], globals := #[], globalInits := #[] }
  let so := { so with strings := soStrings ++ movedS, globals := soGlobals ++ movedG,
                      globalInits := soInits ++ (Array.range' g0 movedG.size).map fun i => typedInits[i]? }
  -- Whether the state before had the symbol: as recorded where the code
  -- changed its entry, and else as now.
  let had (sym : String) : Bool := match s0.symbols with
    | some m => m.contains sym
    | none => match s.symbolsBefore.bind (·[sym]?) with
      | some b => b
      | none => symbols.contains sym
  let gone := (movedS.map (·.symbol) ++ movedG.map (·.symbol)).filter (!had ·)
  let symbols := gone.foldl (fun m sym => m.erase sym) symbols
  let strings := strings.shrink n0
  if movedG.isEmpty then
    { s with strings, globals, symbols, sourceOnly := so, fn := flags fn, vaArgPackUses := vapBefore vap, typedInits,
             linked, linkedObjects, constants, asmLabeledGlobals := asmLabeled, commonSeen, nocommonSeen }
  else
    -- What refers to the objects by index: as in `s0`, for those that
    -- remain (whose entries the code may have changed, `declLocs`). Each
    -- table has entries for objects up to `globals.size` at most (one
    -- just being declared, `declCommon`), only those after `g0` made by
    -- the code, which it erases.
    let hi := globals.size
    let fn := (flags fn).map fun c =>
      let views := c.staticViews
      let c := { c with staticViews := {} }
      { c with staticViews := eraseKeys views g0 hi }
    -- The names the code linked to an object, where it recorded them
    -- (`State.linkedObjects`), as the names that may name a discarded one;
    -- and else every name.
    let notMoved (b : OrdBinding) : Bool := match b with
      | .global i => i < g0
      | _ => true
    let (linked, linkedObjects) := match linkedObjects with
      | some ns =>
        let linked := ns.foldl (init := linked) fun (m : Std.HashMap String OrdBinding) n =>
          if (m[n]?).all notMoved then m else m.erase n
        (linked, some (ns.filter linked.contains))
      | none => (linked.filter fun _ b => notMoved b, none)
    let constants := (Array.range' g0 (hi + 1 - g0)).foldl (init := constants)
      fun (m : Std.HashMap String StaticInit) i => m.erase (linkKey false i)
    { s with strings, globals := globals.shrink g0, symbols, sourceOnly := so, fn, vaArgPackUses := vapBefore vap,
             typedInits := eraseKeys typedInits g0 hi, linked, linkedObjects, constants,
             asmLabeledGlobals := eraseElems asmLabeled g0 hi, commonSeen := eraseElems commonSeen g0 hi,
             nocommonSeen := eraseElems nocommonSeen g0 hi }

/-- `a` with `f` applied to its entries from the `i`-th on, in place. -/
def mapSuffix (a : Array α) (i : Nat) (f : α → α) : Array α := Id.run do
  let mut a := a
  for j in [i:a.size] do
    a := a.modify j f
  return a

/-- `s` with `m` applied to the `typeof` operands, constant expressions
and written parts typed since there were `t0`, `c0` and `w0` of them:
those kept of code whose objects `State.discarding` moved
(`State.movedGlobals`). -/
def State.mapKeptSince (s : State) (m : TypedSource.IdMap) (t0 c0 w0 : Nat) : State :=
  let ts := s.typeofOperands
  let cs := s.constExprs
  let ws := s.writtenParts
  let s := { s with typeofOperands := #[], constExprs := #[], writtenParts := #[] }
  -- (In place: copying the entries before `t0`, `c0` and `w0` took time
  -- in all of them for each such code, quadratic in a function with many,
  -- #454.)
  { s with typeofOperands := mapSuffix ts t0 (·.map m.expr),
           constExprs := mapSuffix cs c0 m.constExpr,
           writtenParts := mapSuffix ws w0 (·.mapExpr m.expr m.qt) }

/-- The numbers of `typeof` operands, constant expressions and written parts
now (`State.mapKeptSince`), read by a call that is not inlined, as
`vmSizeCount` is: computed from a state `s` held while an action runs,
they would be computed after it, keeping the part of `s` that holds those
arrays and the source-only storage alive meanwhile, so that the action
copied them at its first change of each (`discardedMoving`: time quadratic
in a function with many discarded operands that declare a static object,
#454). -/
@[noinline] def keptCounts : ElabM (Nat × Nat × Nat) := do
  let s ← get
  return (s.typeofOperands.size, s.constExprs.size, s.writtenParts.size)

/-- `x`'s result, typed and checked in place but not evaluated (a generic
selection's other associations, the operand of `__builtin_constant_p`, a
type name that is not typed again), as for `State.discarding`: unlike
`typedOnly`, a tag or an enumerator declared there is in scope after it
(C17 6.2.1p4, p7; #344), and its composites, enumerations, functions and
automatic objects are the program's, as those of the operand of `sizeof`
are; its generated names are typing's own (`freshName`), so the program's
other generated names are as without it. -/
def discardedMoving (x : ElabM α) : ElabM (α × Option TypedSource.IdMap) := do
  -- Only what `State.discarding` reads of the state before (#397), with
  -- the symbols whose entries the operand changes recorded as it changes
  -- them (`State.symbolsBefore`), from none.
  -- The uses (`State.extUses`) the operand records are its own, from none
  -- (`usesRegion`), so that those of the objects it declares, which are
  -- discarded, are kept by name (`State.keepUses`) without going through
  -- the uses before it.
  -- So are the names it links to objects (`State.linkedObjects`, #408).
  let s ← get
  let s0 := { s.discardBase with symbols := none }
  let outer := s.symbolsBefore
  let outerLinked := s.linkedObjects
  let u0 := s.extUses
  -- (Their sizes only, so that `s` is not held while `x` runs; read by a
  -- call, `keptCounts`.)
  let (t0, c0, w0) ← keptCounts
  set { s with sourceDepth := s.sourceDepth + 1, symbolsBefore := some {}, linkedObjects := some #[], extUses := {} }
  let r ← try x catch e =>
    modify fun s1 => { s1 with sourceDepth := s0.sourceDepth,
                               symbolsBefore := mergeSymbolsBefore outer s1.symbolsBefore,
                               linkedObjects := mergeLinkedObjects outerLinked s1.linkedObjects,
                               extUses := s1.extUses.fold (·.insert ·) u0 }
    throw e
  -- (The record read from the result, so that `s1` is not kept alive
  -- while `State.discarding` updates its tables; and the uses kept given
  -- to it, which it leaves as they are, so that they are computed from
  -- `s1` before it, not with `s1` kept alive until after it, #408.)
  -- What the operand kept refers to the objects it declared, which are
  -- moved to the source-only storage, by their symbols
  -- (`State.movedGlobals`).
  let moved ← modifyGet fun s1 =>
    let moved := State.movedGlobals s0.globals s1
    let u := s1.keepUses s0.globals none s1.extUses u0
    let s2 := State.discarding s0 { s1 with extUses := u }
    let s2 := match moved with
      | some m => s2.mapKeptSince m t0 c0 w0
      | none => s2
    (moved, { s2 with symbolsBefore := mergeSymbolsBefore outer s2.symbolsBefore,
                      linkedObjects := mergeLinkedObjects outerLinked s2.linkedObjects })
  return (r, moved)

/-- `discardedMoving`'s result. -/
def discarded (x : ElabM α) : ElabM α := do
  return (← discardedMoving x).1

/-- `discarded x`, an expression, which lowering drops (`dropped`), its
references to the objects it declared by their symbols
(`State.movedGlobals`). -/
def typedInPlace (x : ElabM TypedSource.Expr) : ElabM TypedSource.Expr := do
  let (r, moved) ← discardedMoving x
  let r := match moved with
    | some m => m.expr r
    | none => r
  dropped r
  return r

/-- The automatic object (by unique name) that an lvalue designates, or a
part of which it designates: through member selections, the real and
imaginary parts of a complex object, and the result of a statement
expression (as `Expr.node` looks through parentheses and a generic
selection); a compound literal designates its own object. -/
partial def designatedLocal? (e : AExpr) : Option String :=
  match e.node with
  | .var (.local n) => some n
  | .compoundLit n _ _ => some n
  -- (The literal lowering makes of it.)
  | .vaListCopy _ d => some d.name
  | .member b _ _ | .bitField b _ _ | .complexPart _ b => designatedLocal? b
  | .stmtExpr _ _ (some v) => designatedLocal? v
  -- A compound literal of variably modified type after its bounds,
  -- `*(({ bounds }), &lit)` (`Elab/Body.lean`, `compoundLiteral`): that
  -- address is the elaborator's, not the source's.
  | .deref p false =>
    match p.node with
    | .vmTypeName _ a =>
      match a.node with
      | .addrOf x => match x.node with
        | .compoundLit n _ _ => some n
        | _ => none
      | _ => none
    | _ => none
  | _ => none

/-- The source takes the address of the object `e` designates, by `&`, or
(`decay`) by the decay of the array `e`: an automatic object then could
not have been declared `register` (`LocalVar.notRegisterable`), in an
operand evaluated or not. `&` of an object declared `register`, or of a
part of one, is a constraint violation (C11 6.5.3.2p1; GCC: "address of
register variable requested"), and the decay of a `register` array is
undefined (6.3.2.1p3), which GCC accepts, and which leaves the flag
unset. A parameter of a prototype being elaborated is noted with it
(`State.protoParams`): its name in a later parameter's declarator is its
C name. -/
def noteAddress (pos : SrcPos) (e : AExpr) (decay : Bool) : ElabM Unit := do
  let some n := designatedLocal? e | return
  let s ← get
  -- The innermost prototype scope that declares `n` so far, if any: there
  -- `n` is that parameter (a later declaration would hide it).
  match s.protoParams.findIdx? (·.declared.contains n) with
  | some i =>
    let pp := s.protoParams[i]!
    if pp.registers.contains n then
      if decay then return
      fail pos "expr.register-address" "address of register variable requested"
    set { s with protoParams := s.protoParams.set i { pp with addrTaken := pp.addrTaken.insert n } }
  | none =>
    if (s.fn.map (·.registers.contains n)).getD false then
      if decay then return
      fail pos "expr.register-address" "address of register variable requested"
    set { s with addrTaken := s.addrTaken.insert n }

/-- Run `x`, an elaboration of an expression or type name inside an
initialiser, without the initialiser's flexible array member bound
(`State.initFlex`), which is restored afterwards. -/
def withoutInitFlex {α} (x : ElabM α) : ElabM α := do
  let saved := (← get).initFlex
  if saved.isNone then return ← x
  modify fun s => { s with initFlex := none }
  try x finally modify fun s => { s with initFlex := saved }

/-! ## Tables -/

@[inline] def getComposite (id : CompositeId) : ElabM Composite := do
  return (← get).composites[id]!

/-- Replace a composite-table entry, keeping where it was declared. -/
def setComposite (id : CompositeId) (c : Composite) : ElabM Unit :=
  modify fun s =>
    let keep := fun (old : Composite) => { c with fileScope := old.fileScope, inFunction := old.inFunction }
    { s with composites := s.composites.modify id keep, tableEdits := s.tableEdits + 1 }

/-- Count a structure, union or enumerated type declared in the innermost
scope (`Scope.typesDeclared`). -/
def noteTypeDeclared : ElabM Unit := modify fun s =>
  if s.scopes.isEmpty then s else
  { s with scopes := s.scopes.modify (s.scopes.size - 1) fun sc => { sc with typesDeclared := sc.typesDeclared + 1 } }

def newComposite (c : Composite) : ElabM CompositeId := do
  let c := { c with fileScope := ← atFileScope, inFunction := ← inFunctionScope }
  noteTypeDeclared
  -- `modifyGet`, so that the state is not shared while the array grows.
  modifyGet fun s => (s.composites.size, { s with composites := s.composites.push c })

def getEnum (id : EnumId) : ElabM EnumInfo := return (← get).enums[id]!

/-- Replace an enum-table entry, keeping where it was declared. -/
def setEnum (id : EnumId) (e : EnumInfo) : ElabM Unit :=
  modify fun s =>
    let keep := fun (old : EnumInfo) => { e with fileScope := old.fileScope, inFunction := old.inFunction }
    { s with enums := s.enums.modify id keep, tableEdits := s.tableEdits + 1 }

def newEnum (e : EnumInfo) : ElabM EnumId := do
  let e := { e with fileScope := ← atFileScope, inFunction := ← inFunctionScope }
  noteTypeDeclared
  -- `modifyGet`, so that the state is not shared while the array grows.
  modifyGet fun s => (s.enums.size, { s with enums := s.enums.push e })

/-! ## Type properties -/

/-- Size and alignment of a complete object type, or `none` for incomplete
and function types. -/
def typeLayout (s : State) (t : CType) : Option ScalarLayout :=
  TypedSource.layoutWith s.target s.enums s.composites s.chains t

/-- The layout facts of the program typed so far, for the static
initialisers (`TypedSource.StaticCtx`). -/
def State.staticCtx (s : State) : TypedSource.StaticCtx :=
  { target := s.target, composites := s.composites, enums := s.enums, chains := s.chains }

/-! ## Variably modified types -/

/-- Whether an array length is a variable one (`[n]` or `[*]`). -/
def _root_.LeanCFrontend.Ast.ArrayLen.isVariable : ArrayLen → Bool
  | .variable _ | .unspecified => true
  | _ => false

/-- Variable length array types (C11 6.7.6.2p4): arrays whose length is
variable, or whose element type is one. Their size is not constant. -/
partial def _root_.LeanCFrontend.Ast.CType.isVLA : CType → Bool
  | .array e n => n.isVariable || e.ty.isVLA
  | _ => false

/-- Variably modified types (C11 6.7.6p3): a variable length array type
in the nested sequence of declarators (arrays, pointers and function
return types). -/
partial def _root_.LeanCFrontend.Ast.CType.isVM : CType → Bool
  | .array e n => n.isVariable || e.ty.isVM
  | .pointer q => q.ty.isVM
  | .function f => f.ret.ty.isVM
  | .atomic b _ _ => b.isVM
  | _ => false

/-! ### `isVM` on shared types

A typedef's type is shared by the types written with it, so a chain of
typedefs, each adding a level (`typedef T1 *T2; ...`), or one typedef of
a deep type used many times, makes the types much larger than the
declarations: `isVM` walks the whole type at each use (issue #88).
`isVMM` decides a deep type through a memo of the nodes it has decided
(`State.nonVM`, `TypeMemo.query` of `TypeMemo.vmDag`, which is `isVM`
negated), keyed by their address: each node of the program's types is
walked once, iteratively, and nodes are never compared structurally. -/

/-- `t.isVM` when it is decided within the first `n` levels of `t`. -/
def isVMShallow : Nat → CType → Option Bool
  | 0, _ => none
  | n + 1, .array e l => if l.isVariable then some true else isVMShallow n e.ty
  | n + 1, .pointer q => isVMShallow n q.ty
  | n + 1, .function f => isVMShallow n f.ret.ty
  | n + 1, .atomic b _ _ => isVMShallow n b
  | _, _ => some false

/-- `t.isVM`: directly for a type of at most 16 levels (most types), and
otherwise through the memo of the types found not variably modified
(`State.nonVM`). -/
def isVMM (t : CType) : ElabM Bool :=
  match isVMShallow 16 t with
  | some r => pure r
  | none => modifyGet fun s =>
    let M := s.nonVM
    let s := { s with nonVM := TypeMemo.Cache.empty _ }
    let r := TypeMemo.query TypeMemo.vmDag M t
    (!r.1.1, { s with nonVM := r.1.2 })

/-- The type of the global object lifted from a block-scope static object
of variably modified type `t`: the variable length array pointees made
incomplete arrays, compatible with them (C11 6.7.6.2p6). `none` when an
array of unknown size could not take the place of one (`int (*)[n][m]`). -/
partial def staticVMType? : CType → Option CType
  | .pointer q =>
    match q.ty with
    | .array e (.variable _) => if e.ty.isVM then none else some (.pointer (.mk (.array e .incomplete) q.quals none))
    | t => if !t.isVM then some (.pointer q) else (staticVMType? t).map fun t' => .pointer (.mk t' q.quals none)
  | .array e n =>
    if n.isVariable then none else (staticVMType? e.ty).map fun t' => .array (.mk t' e.quals none) n
  -- A function returning a pointer to a variable length array: compatible
  -- with the one returning a pointer to an incomplete array (6.7.6.3p15).
  | .function f =>
    if !f.ret.ty.isVM then some (.function f)
    else (staticVMType? f.ret.ty).map fun r => .function (.mk (.mk r f.ret.quals none) f.params f.variadic f.prototyped)
  | .atomic b sz al => (staticVMType? b).map (.atomic · sz al)
  | t => if t.isVM then none else some t

/-- Whether a K&R definition's function type, which has a prototype (one
visible at the definition, or a later one), is printed as it is: when no
incoming parameter is variably modified. Its parameter types are then
compatible with the promoted ones, and the calls made under the prototype
converted their arguments to them. -/
def knrKeepsPrototype (ft : FunType) (b : FunctionBody) : Bool :=
  b.knr && ft.prototyped && ft.params.length == b.params.size && !b.params.any (·.incoming.ty.isVM)

/-- The printed incoming type of a K&R parameter (`--emit=c`, and the
prototype `--emit=decls` lists): for a variably modified one, its variable
length arrays incomplete (`staticVMType?`), as the body sets the bounds. -/
def knrIncoming (p : Param) : QualType :=
  if p.incoming.ty.isVM then
    match staticVMType? p.incoming.ty with
    | some t => .mk t p.incoming.quals none
    -- No such type (`int (*)[n][m]`): the incoming pointer is printed as
    -- `void *` (or, for a pointer to a function, `void (*)()`), which the
    -- body converts to the declared type.
    | none => match p.incoming.ty with
      | .pointer (.mk (.function _) _ _) =>
        .mk (.pointer (.ofType (.function (.mk (.ofType .void) [] false false)))) p.incoming.quals none
      | _ => .mk (.pointer (.ofType .void)) p.incoming.quals none
  else p.incoming

/-- A K&R parameter declared as an array with qualifiers in its brackets
(`int a[const static n];`, 6.7.6.3p7), whose type differs from the
incoming one by those qualifiers only: `--emit=c` declares it in the
parameter list with them (`int *const a`), not as a local initialised from
an incoming parameter, so that its outer bound stays on it, and
`--emit=decls` lists it so (#165). -/
def knrQualifiedArray (p : Param) : Bool :=
  p.outerBound.isSome && !p.var.type.ty.isVM && p.incoming.ty.same p.var.type.ty

mutual
/-- The type with every variable bound replaced by `[*]`: the type of a
parameter in a function type (6.7.6.3p12), which callers see. -/
partial def eraseBounds (q : QualType) : QualType :=
  .mk (eraseBoundsT q.ty) q.quals q.written
partial def eraseBoundsT : CType → CType
  | .array e n => .array (eraseBounds e) (if n.isVariable then .unspecified else n)
  | .pointer q => .pointer (eraseBounds q)
  | .function (.mk r ps v p) => .function (.mk (eraseBounds r) ps v p)
  | .atomic b sz al => .atomic (eraseBoundsT b) sz al
  | t => t
end

/-- Whether `--emit=c` prints a definition in K&R form: a K&R one with a
parameter of variably modified type (`knrPrototypeParam`, `Emit.functionDef`). -/
def knrForm (b : FunctionBody) : Bool := b.knr && b.params.any (·.var.type.ty.isVM)

/-- The type of a K&R parameter in the prototype `--emit=c` declares the
function with (and `--emit=decls` lists): `knrIncoming`, except that in a
definition with a variably modified parameter, which `--emit=c` prints in
K&R form with the declared types, an incoming pointer that has no type
with incomplete arrays (`int (*)[n][m]`) is the incoming type with `[*]`
bounds, compatible with the declared one, rather than `void *` (#216).
`knrForm` is `knrForm b` of the definition, computed once for all its
parameters. -/
def knrPrototypeParam (knrForm : Bool) (p : Param) : QualType :=
  if knrForm && p.incoming.ty.isVM &&
      (staticVMType? p.incoming.ty).isNone then
    eraseBounds p.incoming
  else knrIncoming p

/-- Whether a type has a `[*]` bound, through arrays, pointers, function
return types and atomic types. -/
partial def hasUnspecifiedBound : CType → Bool
  | .array e n => n matches .unspecified || hasUnspecifiedBound e.ty
  | .pointer q => hasUnspecifiedBound q.ty
  | .function f => hasUnspecifiedBound f.ret.ty
  | .atomic b _ _ => hasUnspecifiedBound b
  | _ => false

/-- Whether `--emit=c` prints a constant `sizeof` (`alignof = false`) or
`_Alignof` node of operand type `q` as the operator applied to the type,
rather than as its value (`docs/AST.md`, *`--emit=c`*): the type
has no `[*]` bound, which a type name there cannot have, and, for `_Alignof`, no
alignment of an aligned type on it or on its array elements, which the
output does not spell (it has no typedef names). The normalisation of
`--emit=decls` prints the other nodes as their values. -/
def typeQuerySpelled (alignof : Bool) (q : QualType) : Bool :=
  !hasUnspecifiedBound q.ty && (!alignof || (q.quals.align == 0 && elemsUnaligned q.ty))
where
  elemsUnaligned : CType → Bool
    | .array (.mk e eq _) _ => eq.align == 0 && elemsUnaligned e
    | _ => true

/-- The hidden bounds a type refers to, through arrays, pointers and
function return types. -/
partial def vmBounds : CType → List String
  | .array e (.variable b) => b :: vmBounds e.ty
  | .array e _ => vmBounds e.ty
  | .pointer q => vmBounds q.ty
  | .function f => vmBounds f.ret.ty
  | .atomic b _ _ => vmBounds b
  | _ => []

/-- The alignment of a complete object type, a variable length array
type included (whose size is not constant, so `typeLayout` has none). -/
partial def typeAlign? (s : State) : CType → Option Nat
  | .array e n =>
    if n.isVariable || e.ty.isVLA then (typeAlign? s e.ty).map (max · e.quals.align)
    else (typeLayout s (.array e n)).map (·.align)
  | t => (typeLayout s t).map (·.align)

/-- The size and alignment of an object of the qualified type `q`: its
type's, with the alignment of an aligned typedef or pointer declarator
(`Quals.align`, which only raises it). -/
def qualLayout (s : State) (q : QualType) : Option ScalarLayout :=
  (typeLayout s q.ty).map fun l => ⟨l.size, max l.align q.quals.align⟩

/-- The alignment of an object of the qualified type `q`, a variable
length array type included (`typeAlign?`, `qualLayout`). -/
def qualAlign? (s : State) (q : QualType) : Option Nat :=
  (typeAlign? s q.ty).map (max · q.quals.align)

/-- The atomic version of a type (C11 6.2.5p27): its size, and the
alignment the target gives it. `none` for an incomplete base. -/
def atomicOf? (s : State) (base : CType) : Option CType :=
  (typeLayout s base).map fun l => .atomic base l.size (s.target.atomicAlign l.size l.align)

@[inline] def layoutOf? (t : CType) : ElabM (Option ScalarLayout) := return typeLayout (← get) t

/-- Record the array type `c` a declarator forms, `.array e len`, in the
memo of array types (`State.chains`), from its element's entry: constant
time. -/
def recordArray (e : QualType) (len : ArrayLen) (c : CType) (hc : c = .array e len) : ElabM Unit :=
  modify fun s =>
    let M := s.chains
    let s := { s with chains := Squash.mk .empty }
    { s with chains := TypeMemo.ChainMemo.record M e len c hc }

/-- `qualLayout` in the current state. -/
@[inline] def qualLayoutOf? (q : QualType) : ElabM (Option ScalarLayout) := return qualLayout (← get) q

/-- Whether `t` is complete in `s`: `(typeLayout s t).isSome`
(`State.complete_eq`), without making the layout for the types whose
completeness their constructor or their table entry tells (ledger 72). -/
def State.complete (s : State) : CType → Bool
  | .void | .function _ => false
  | .int _ | .float _ | .complex _ | .pointer _ | .nullptr => true
  | .enum id => match s.enums[id]? with
    | some e => e.complete
    | none => false
  | .composite id => match s.composites[id]? with
    | some c => c.complete
    | none => false
  | t => (typeLayout s t).isSome

theorem State.complete_eq (s : State) (t : CType) : s.complete t = (typeLayout s t).isSome := by
  cases t <;> simp only [State.complete, typeLayout, TypedSource.layoutWith] <;>
    first
    | rfl
    | (split <;> simp_all <;> split <;> simp_all)

@[inline] def isComplete (t : CType) : ElabM Bool := return (← get).complete t

/-- Whether a type is a structure with a flexible array member, or a union
with such a member (through unions). Each composite's answer is computed
once, when it is completed (`noteFlexContaining`), so this takes constant
time however the types share members. -/
def containsFlexibleArray (t : CType) : ElabM Bool := do
  match t with
  | .composite id => return (← get).flexContaining.contains id
  | _ => return false

/-- Record whether a composite just completed contains a flexible array
member: it has one itself, or it is a union with a member that does (whose
answer is already recorded, as members are complete). -/
def noteFlexContaining (id : CompositeId) : ElabM Unit := do
  let c ← getComposite id
  let mut yes := c.hasFlexibleArray
  if c.isUnion && !yes then
    for m in c.members do
      if ← containsFlexibleArray m.type.ty then yes := true; break
  if yes then modify fun s => { s with flexContaining := s.flexContaining.insert id }

/-- Whether an object of this type has an atomic part. Each composite's
answer is recorded once, when it is completed (`noteAtomicContaining`), so
this takes time linear in the type's own description, whatever its
composites share. -/
partial def containsAtomic (s : State) : CType → Bool
  | .atomic .. => true
  | .array e _ => containsAtomic s e.ty
  | .composite c => s.atomicContaining.contains c
  | _ => false

/-- Record whether a composite just completed has an atomic part: a member
has one (whose composites are complete, so already recorded). -/
def noteAtomicContaining (id : CompositeId) : ElabM Unit := do
  let c ← getComposite id
  let s ← get
  if c.members.any fun m => containsAtomic s m.type.ty then
    modify fun s => { s with atomicContaining := s.atomicContaining.insert id }

/-- The index of a standard integer kind in `IntKind.all` (0 for a `bits`
kind, which is not one). -/
def _root_.LeanCFrontend.IntKind.stdIdx : IntKind → Nat
  | .bool => 0
  | .char => 1
  | .schar => 2
  | .uchar => 3
  | .short => 4
  | .ushort => 5
  | .int => 6
  | .uint => 7
  | .long => 8
  | .ulong => 9
  | .llong => 10
  | .ullong => 11
  | .int128 => 12
  | .uint128 => 13
  | .bits .. => 0

/-- The integer kind of an integer or enumerated type. -/
def intKindOf? (s : State) : CType → Option IntKind
  | .int k => some k
  | .enum id => s.enums[id]?.map (·.compatible)
  | _ => none

/-- `some k` for each standard integer kind `k`, by `IntKind.stdIdx`. -/
def intKindSomeTable : Array (Option IntKind) :=
  #[some .bool, some .char, some .schar, some .uchar, some .short, some .ushort, some .int,
    some .uint, some .long, some .ulong, some .llong, some .ullong, some .int128, some .uint128]

/-- `intKindOf?`, whose value for each standard kind is a constant of the
compiled program (`intKindSomeTable`) rather than made at each call
(`intKindOf?_eq_intKindOfC?`, ledger 72). -/
def intKindOfC? (s : State) : CType → Option IntKind
  | .int (.bits sg w) => some (.bits sg w)
  | .int k => intKindSomeTable[k.stdIdx]!
  | .enum id => s.enums[id]?.map (·.compatible)
  | _ => none

@[csimp] theorem intKindOf?_eq_intKindOfC? : @intKindOf? = @intKindOfC? := by
  funext s t
  cases t <;> try rfl
  next k => cases k <;> rfl

def _root_.LeanCFrontend.Ast.CType.isInteger : CType → Bool
  | .int _ | .enum _ => true
  | _ => false

/-- Arithmetic types (C11 6.2.5p18): integer, real floating and complex. -/
def _root_.LeanCFrontend.Ast.CType.isArithmetic : CType → Bool
  | .int _ | .enum _ | .float _ | .complex _ => true
  | _ => false

/-- Real types (C11 6.2.5p17): integer and real floating types. -/
def _root_.LeanCFrontend.Ast.CType.isReal : CType → Bool
  | .int _ | .enum _ | .float _ => true
  | _ => false

def _root_.LeanCFrontend.Ast.CType.isComplex : CType → Bool
  | .complex _ => true
  | _ => false

def _root_.LeanCFrontend.Ast.CType.isScalar : CType → Bool
  | .int _ | .enum _ | .float _ | .complex _ | .pointer _ | .nullptr => true
  | _ => false

def _root_.LeanCFrontend.Ast.CType.isPointer : CType → Bool
  | .pointer _ => true
  | _ => false

def _root_.LeanCFrontend.Ast.CType.isVoid : CType → Bool
  | .void => true
  | _ => false

def _root_.LeanCFrontend.Ast.CType.isFunction : CType → Bool
  | .function _ => true
  | _ => false

def _root_.LeanCFrontend.Ast.CType.isArray : CType → Bool
  | .array _ _ => true
  | _ => false

/-- `long double` and `long double _Complex`, whose values are supported
only when the frontend has values of the target's `long double` format
(`Target.longDoubleValues`, `requireLongDouble`). -/
def _root_.LeanCFrontend.Ast.CType.isLongDouble : CType → Bool
  | .float .longDouble | .complex .longDouble => true
  | _ => false

/-- Whether values of type `ty` are unsupported because it is `long
double` on a target whose `long double` format the frontend has no values
of (`Target.longDoubleValues`, which holds on every built-in target), or
`long double _Complex` (whose values are never supported). -/
def unsupportedLongDouble (ty : CType) : ElabM Bool :=
  return ty == .complex .longDouble || (ty == .float .longDouble && !(← target).longDoubleValues)

/-- A value of type `ty` is used at `pos`. A `long double _Complex` value
is rejected (`unsupported.long-double`); so is a `long double` value
(with `msg`) unless the frontend has values of the target's `long double`
format (`Target.longDoubleValues`: binary64, binary128 or x87 extended), where it is
accepted, and reported as
`profile.long-double` when the profile rejects the class. -/
def requireLongDoubleOf (pos : SrcPos) (ty : CType)
    (msg : String := "long double values are not supported") : ElabM Unit := do
  if ty == .complex .longDouble then
    failUnsupported pos .longDouble "unsupported.long-double" "long double _Complex values are not supported"
  if ty == .float .longDouble then
    if (← target).longDoubleValues then profileCheck pos .longDouble
    else failUnsupported pos .longDouble "unsupported.long-double" msg

/-- `requireLongDoubleOf`, at each call only a test of the type's
constructors but for a `long double` type, the only one it checks (ledger
72). -/
@[inline] def requireLongDouble (pos : SrcPos) (ty : CType)
    (msg : String := "long double values are not supported") : ElabM Unit :=
  match ty with
  | .float .longDouble | .complex .longDouble => requireLongDoubleOf pos ty msg
  | _ => pure ()

def intType (k : IntKind) : QualType := .ofType (.int k)

/-- `intType` of each standard kind, by `IntKind.stdIdx`. -/
def intTypeTable : Array QualType :=
  #[.ofType (.int .bool), .ofType (.int .char), .ofType (.int .schar), .ofType (.int .uchar),
    .ofType (.int .short), .ofType (.int .ushort), .ofType (.int .int), .ofType (.int .uint),
    .ofType (.int .long), .ofType (.int .ulong), .ofType (.int .llong), .ofType (.int .ullong),
    .ofType (.int .int128), .ofType (.int .uint128)]

/-- `intType`, whose value for each standard kind is a constant of the
compiled program (`intTypeTable`) rather than made at each call
(`intType_eq_intTypeC`, ledger 72). -/
def intTypeC : IntKind → QualType
  | .bits sg w => .ofType (.int (.bits sg w))
  | k => intTypeTable[k.stdIdx]!

@[csimp] theorem intType_eq_intTypeC : @intType = @intTypeC := by
  funext k; cases k <;> rfl

@[inline] def sizeTType : ElabM QualType := return intType (← target).sizeT

/-- The integer promotion of an integer kind (C11 6.3.1.1p2). -/
def promoteKind (t : Target) (k : IntKind) : IntKind :=
  if k.rank < IntKind.int.rank then
    if t.intMax k ≤ t.intMax .int then .int else .uint
  else k

/-- The unsigned integer kind of the same rank. -/
def _root_.LeanCFrontend.IntKind.toUnsigned : IntKind → IntKind
  | .char | .schar => .uchar
  | .short => .ushort
  | .int => .uint
  | .long => .ulong
  | .llong => .ullong
  | .int128 => .uint128
  | .bits _ w => .bits false w
  | k => k

/-- The common integer kind of the usual arithmetic conversions, for two
promoted kinds (C11 6.3.1.8p1). -/
def commonIntKind (t : Target) (a b : IntKind) : IntKind :=
  if a == b then a
  else if t.isSigned a == t.isSigned b then
    if a.rank ≥ b.rank then a else b
  else
    let (u, sg) := if t.isSigned a then (b, a) else (a, b)
    if u.rank ≥ sg.rank then u
    else if t.intMax u ≤ t.intMax sg then sg
    else sg.toUnsigned

/-- Whether `v` is representable in integer kind `k`. -/
def fitsIn (t : Target) (k : IntKind) (v : Int) : Bool :=
  t.intMin k ≤ v && v ≤ (t.intMax k : Int)

/-- Convert `v` to integer kind `k` (C11 6.3.1.3): modulo 2^width for
unsigned kinds; for signed kinds GCC also reduces modulo 2^width
(`Target.wrapInt`, which lowering uses too). -/
@[inline] def wrapTo (t : Target) (k : IntKind) (v : Int) : Int := t.wrapInt k v

/-! ## Compatibility and composite types (C11 6.2.7)

Types share their components (a typedef used twice in the type it names is
the same value twice), so a type can be exponentially larger as a tree than
in memory (issue #19). Both walks take a pointer-equality shortcut at every
level (`withPtrEq`), and otherwise take one structural step, so a shared
component costs constant time. Two types built separately share nothing
(two chains of typedefs of the same function types, issue #329), so the
walks compare the components of function types through a memo of the
pairs of nodes compared so far, by their addresses (`Ast.PairMemo`), and
no pair of parts of the two types is compared twice.

Compatibility is `compatSpecC`, structural and total, and reflexive
(`compatSpecC_refl`); the walk is `compatCP`, which returns it with the
proof (`Ast.ptrEqOr`): structural where a function type's components have
no components of their own (`FunType.isFlatParts`), and otherwise
`compatFM`, through one memo for the whole function type (its parameters
can repeat one pair of nodes). The composite type is `compSpecC`, computed
by `compCM`
(through the memo of its pairs, `compPair`) together with whether the two
types are equal (`TypeIntern.eqC`, typedef names included); two equal types
are their own composite (with the qualifiers and typedef names of the
first, and an unprototyped function type without parameters, as the
elaborator builds every one), which the shortcut returns as it is, shared,
and a composite whose components are the first type's own is the first
type's node (`Ast.preferOld`), so that it shares the first type's nodes
and the checker's memos of types find them (flat components too, which
are not recorded in the memo). The public functions (`compatibleType`,
`compositeType` and the others) are the structural specifications, which
the kernel reduces, computed by the walks in compiled code (`@[csimp]`). -/

/-- A parameter type compatible with an unprototyped declaration must be
compatible with its default argument promotion (6.7.6.3p15). An atomic
type is unchanged by the promotions exactly when its base is, as GCC
reads it (`int f(); int f(_Atomic short);` conflict, `_Atomic int` does
not). -/
def selfPromoting (s : State) : CType → Bool
  | .float .float => false
  | .atomic b _ _ => selfPromoting s b
  | t => match intKindOf? s t with
    | some k => promoteKind s.target k == k
    | none => true

/-- Enumerated type `x` is complete and compatible with integer kind `k`.
An incomplete enum (a GNU forward declaration) is compatible with no
integer type: its compatible type is not known yet. -/
def enumCompatInt (s : State) (x : EnumId) (k : IntKind) : Bool :=
  (s.enums[x]?.bind fun e => if e.complete then some e.compatible else none) == some k

/-- Whether `t` is an enumerated type that is incomplete at this point:
declared by a GNU forward declaration (`enum E;`) and not yet defined.
A conversion to it is an error, as in GCC ("conversion to incomplete
type"), even when the enum is defined later: its compatible type is not
known yet (#176). -/
def isIncompleteEnum (s : State) : CType → Bool
  | .enum x => !(s.enums[x]?.any (·.complete))
  | _ => false

/-- Array lengths agree where both are known constants. -/
def lenCompat : ArrayLen → ArrayLen → Bool
  | .fixed i, .fixed j => i == j
  | _, _ => true

mutual
/-- Compatible types (C11 6.2.7p1). -/
def compatSpecC (s : State) : CType → CType → Bool
  | .void, .void => true
  | .int x, .int y => x == y
  | .enum x, .enum y => x == y
  | .enum x, .int k => enumCompatInt s x k
  | .int k, .enum x => enumCompatInt s x k
  | .float x, .float y => x == y
  | .complex x, .complex y => x == y
  | .pointer p, .pointer q => compatSpecQ s p q
  | .array e n, .array f m => compatSpecQ s e f && lenCompat n m
  | .function f, .function g => compatSpecF s f g
  | .composite x, .composite y => x == y
  | .nullptr, .nullptr => true
  -- Of any layouts: the atomic versions of a structure or union GCC lays
  -- out before and after its completion (`atomic base 0 0` while it is
  -- elaborated) are compatible, as in GCC (docs/AST.md, *Atomic types*).
  | .atomic x _ _, .atomic y _ _ => compatSpecC s x y
  | _, _ => false
termination_by structural a => a
def compatSpecQ (s : State) : QualType → QualType → Bool
  | .mk t q _, .mk t' q' _ => q.cvr == q'.cvr && compatSpecC s t t'
termination_by structural a => a
def compatSpecF (s : State) : FunType → FunType → Bool
  | .mk r ps v p, .mk r' ps' v' p' =>
    compatSpecQ s r r' &&
    match p, p' with
    | true, true => v == v' && compatSpecL s ps ps'
    | true, false => !v && ps.all (fun q => selfPromoting s q.ty)
    | false, true => !v' && ps'.all (fun q => selfPromoting s q.ty)
    | false, false => true
termination_by structural f => f
/-- Parameter lists of the same length whose unqualified types are
pairwise compatible. -/
def compatSpecL (s : State) : List QualType → List QualType → Bool
  | [], [] => true
  | .mk t _ _ :: as, .mk t' _ _ :: bs => compatSpecC s t t' && compatSpecL s as bs
  | _, _ => false
termination_by structural l => l
end

theorem lenCompat_refl (n : ArrayLen) : lenCompat n n = true := by
  cases n <;> simp [lenCompat]

mutual
theorem compatSpecC_refl (s : State) : ∀ t : CType, compatSpecC s t t = true
  | .void | .int _ | .enum _ | .float _ | .complex _ | .composite _ | .nullptr => by
    simp [compatSpecC]
  | .pointer a => by simp [compatSpecC, compatSpecQ_refl s a]
  | .array a n => by simp [compatSpecC, compatSpecQ_refl s a, lenCompat_refl]
  | .function f => by simp [compatSpecC, compatSpecF_refl s f]
  | .atomic a _ _ => by simp [compatSpecC, compatSpecC_refl s a]
theorem compatSpecQ_refl (s : State) : ∀ a : QualType, compatSpecQ s a a = true
  | .mk t _ _ => by simp [compatSpecQ, compatSpecC_refl s t]
theorem compatSpecF_refl (s : State) : ∀ f : FunType, compatSpecF s f f = true
  | .mk r ps _ p => by
    cases p <;> simp [compatSpecF, compatSpecQ_refl s r, compatSpecL_refl s ps]
theorem compatSpecL_refl (s : State) : ∀ l : List QualType, compatSpecL s l l = true
  | [] => by simp [compatSpecL]
  | .mk t _ _ :: as => by simp [compatSpecL, compatSpecC_refl s t, compatSpecL_refl s as]
end

/-- Pairs of types found compatible or not, by the pair of their addresses
(`PairMemo`). -/
abbrev CompatMemo (s : State) := PairMemo (compatSpecC s)

/-- What the walks of `compatCM` return: the memo, and the result. -/
abbrev CompatRes (s : State) (x : Bool) := PairRes (compatSpecC s) x

mutual
/-- `compatSpecC`, with the pointer-equality shortcut at every type
(`PairMemo.sameOr`), and each pair of the components of function
types (`compatPartM`) through the memo. (Each a `partial def` whose result
carries its proof.) -/
partial def compatCM (s : State) (S : Squash (CompatMemo s)) (a b : CType) :
    CompatRes s (compatSpecC s a b) :=
  PairMemo.sameOr (fun _ => true) (compatSpecC_refl s) S a b fun _ =>
    match a, b with
    | .pointer p, .pointer q =>
      let r := compatQM s S p q
      ⟨r.1, by simp [compatSpecC, r.2]⟩
    | .array e n, .array f m =>
      if hl : lenCompat n m = true then
        let r := compatQM s S e f
        ⟨r.1, by simp [compatSpecC, r.2, hl]⟩
      else ⟨(S, false), by simp [compatSpecC, hl]⟩
    | .function f, .function g =>
      let r := compatFM s S f g
      ⟨r.1, by simp [compatSpecC, r.2]⟩
    | .atomic x _ _, .atomic y _ _ =>
      let r := compatCM s S x y
      ⟨r.1, by simp [compatSpecC, r.2]⟩
    | a, b => ⟨(S, compatSpecC s a b), rfl⟩

/-- A component of a function type: types without components directly,
others through the memo (the return type and the parameters of one level
of two chains of typedefs built separately are the same pair of nodes). -/
partial def compatPartM (s : State) (S : Squash (CompatMemo s)) (a b : CType) :
    CompatRes s (compatSpecC s a b) :=
  PairMemo.part (fun _ => true) (compatSpecC_refl s) S a b (fun _ => ⟨compatSpecC s a b, rfl⟩)
    fun S => compatCM s S a b

partial def compatQM (s : State) (S : Squash (CompatMemo s)) (a b : QualType) :
    CompatRes s (compatSpecQ s a b) :=
  match a, b with
  | .mk t q _, .mk t' q' _ =>
    -- The qualifiers first: a mismatch there ends the walk.
    if hq : (q.cvr == q'.cvr) = true then
      let r := compatCM s S t t'
      ⟨r.1, by simp only [compatSpecQ, r.2, hq, Bool.true_and]⟩
    else ⟨(S, false), by simp only [compatSpecQ]; simp [hq]⟩

partial def compatFM (s : State) (S : Squash (CompatMemo s)) (f g : FunType) :
    CompatRes s (compatSpecF s f g) :=
  match f, g with
  | .mk (.mk r rq rw) ps v p, .mk (.mk r' rq' rw') ps' v' p' =>
    if hq : (rq.cvr == rq'.cvr) = true then
      let rr := compatPartM s S r r'
      if hr : rr.1.2 = true then
        match p, p' with
        | true, true =>
          if hv : (v == v') = true then
            let rl := compatLM s rr.1.1 ps ps'
            ⟨rl.1, by simp [compatSpecF, compatSpecQ, ← rr.2, hr, hq, rl.2, hv]⟩
          else ⟨(rr.1.1, false), by simp [compatSpecF, compatSpecQ] at hv ⊢; simp [hv]⟩
        | true, false =>
          ⟨(rr.1.1, !v && ps.all (fun q => selfPromoting s q.ty)), by
            simp [compatSpecF, compatSpecQ, ← rr.2, hr, hq]⟩
        | false, true =>
          ⟨(rr.1.1, !v' && ps'.all (fun q => selfPromoting s q.ty)), by
            simp [compatSpecF, compatSpecQ, ← rr.2, hr, hq]⟩
        | false, false => ⟨(rr.1.1, true), by simp [compatSpecF, compatSpecQ, ← rr.2, hr, hq]⟩
      else ⟨(rr.1.1, false), by simp [compatSpecF, compatSpecQ, ← rr.2, hr]⟩
    else ⟨(S, false), by simp [compatSpecF, compatSpecQ] at hq ⊢; simp [hq]⟩

partial def compatLM (s : State) (S : Squash (CompatMemo s)) (l l' : List QualType) :
    CompatRes s (compatSpecL s l l') :=
  match l, l' with
  | [], [] => ⟨(S, true), by simp [compatSpecL]⟩
  | .mk t _ _ :: as, .mk t' _ _ :: bs =>
    let r := compatPartM s S t t'
    if hr : r.1.2 = true then
      let rs := compatLM s r.1.1 as bs
      ⟨rs.1, by simp [compatSpecL, ← r.2, hr, rs.2]⟩
    else ⟨(r.1.1, false), by simp [compatSpecL, ← r.2, hr]⟩
  | [], _ :: _ | _ :: _, [] => ⟨(S, false), by simp [compatSpecL]⟩
end

/-- `compatSpecF`, through a memo of its own (`compatFM`). -/
def compatFF (s : State) (f g : FunType) : { r : Bool // r = compatSpecF s f g } :=
  ⟨(compatFM s default f g).1.2, (compatFM s default f g).2⟩

mutual
/-- `compatSpecC`, with the pointer-equality shortcut at every type, and
the function types whose components are not all flat
(`FunType.isFlatParts`) through the memo, one for each (`compatFF`), from
there on: most types are small, and compared directly. -/
def compatCP (s : State) (a b : CType) : { r : Bool // r = compatSpecC s a b } :=
  ptrEqOr withPtrEq (fun _ _ _ _ => rfl) (compatSpecC_refl s) a b fun _ =>
    match a, b with
    | .pointer p, .pointer q =>
      ⟨(compatQP s p q).1, by simp [compatSpecC, (compatQP s p q).2]⟩
    | .array e n, .array f m =>
      ⟨(compatQP s e f).1 && lenCompat n m, by simp [compatSpecC, (compatQP s e f).2]⟩
    | .function f, .function g =>
      ⟨(compatFP s f g).1, by simp [compatSpecC, (compatFP s f g).2]⟩
    | .atomic x _ _, .atomic y _ _ =>
      ⟨(compatCP s x y).1, by simp [compatSpecC, (compatCP s x y).2]⟩
    | a, b => ⟨compatSpecC s a b, rfl⟩
termination_by structural a
def compatQP (s : State) (a b : QualType) : { r : Bool // r = compatSpecQ s a b } :=
  ptrEqOr withPtrEq (fun _ _ _ _ => rfl) (compatSpecQ_refl s) a b fun _ =>
    match a, b with
    | .mk t q _, .mk t' q' _ =>
      -- The qualifiers first: a mismatch there ends the walk.
      ⟨q.cvr == q'.cvr && (compatCP s t t').1, by simp [compatSpecQ, (compatCP s t t').2]⟩
termination_by structural a
def compatFP (s : State) (f g : FunType) : { r : Bool // r = compatSpecF s f g } :=
  if f.isFlatParts then
    match f, g with
    | .mk (.mk r rq rw) ps v p, .mk (.mk r' rq' rw') ps' v' p' =>
      ⟨rq.cvr == rq'.cvr && (compatCP s r r').1 &&
        (match p, p' with
         | true, true => v == v' && (compatLP s ps ps').1
         | true, false => !v && ps.all (fun q => selfPromoting s q.ty)
         | false, true => !v' && ps'.all (fun q => selfPromoting s q.ty)
         | false, false => true), by
        cases p <;> cases p' <;> simp [compatSpecF, compatSpecQ, (compatCP s r r').2, (compatLP s ps ps').2]⟩
  else compatFF s f g
termination_by structural f
def compatLP (s : State) : (l l' : List QualType) → { r : Bool // r = compatSpecL s l l' }
  | [], [] => ⟨true, by simp [compatSpecL]⟩
  | .mk t _ _ :: as, .mk t' _ _ :: bs =>
    ⟨(compatCP s t t').1 && (compatLP s as bs).1, by
      simp [compatSpecL, (compatCP s t t').2, (compatLP s as bs).2]⟩
  | [], _ :: _ | _ :: _, [] => ⟨false, by simp [compatSpecL]⟩
termination_by structural l => l
end

/-- Whether two types are compatible (C11 6.2.7). By the structural
specification, so that the kernel reduces it; the compiled code computes
it by `compatCP` (`@[csimp]`), and the others likewise. -/
def compatibleType (s : State) (a b : CType) : Bool := compatSpecC s a b
def compatibleQual (s : State) (a b : QualType) : Bool := compatSpecQ s a b
def compatibleFun (s : State) (f g : FunType) : Bool := compatSpecF s f g

def compatibleTypeFast (s : State) (a b : CType) : Bool := (compatCP s a b).1
def compatibleQualFast (s : State) (a b : QualType) : Bool := (compatQP s a b).1
def compatibleFunFast (s : State) (f g : FunType) : Bool := (compatFP s f g).1

@[csimp] theorem compatibleType_eq_fast : @compatibleType = @compatibleTypeFast := by
  funext s a b; exact (compatCP s a b).2.symm
@[csimp] theorem compatibleQual_eq_fast : @compatibleQual = @compatibleQualFast := by
  funext s a b; exact (compatQP s a b).2.symm
@[csimp] theorem compatibleFun_eq_fast : @compatibleFun = @compatibleFunFast := by
  funext s f g; exact (compatFP s f g).2.symm

/-- Whether two (incompatible) types differ where GCC treats a parameter of
a transparent union type as compatible with one of a member's type (GCC's
`type_lists_compatible_p`: `int f(U); int f(int *p) { ... }` for `U` with
an `int *` member). The frontend does not: such declarations and
conversions are `unsupported.transparent-union` (docs/AST.md, *Transparent
unions*). -/
partial def transparentParamsDiffer (s : State) (a b : CType) : Bool :=
  match a, b with
  | .pointer p, .pointer q => transparentParamsDiffer s p.ty q.ty
  | .array p _, .array q _ => transparentParamsDiffer s p.ty q.ty
  | .function f, .function g =>
    f.params.length == g.params.length &&
      ((f.params.zip g.params).any fun (x, y) =>
        memberOf x.ty y.ty || memberOf y.ty x.ty || transparentParamsDiffer s x.ty y.ty)
  | _, _ => false
where
  memberOf (u t : CType) : Bool :=
    match u.nonAtomic with
    | .composite id =>
      match s.composites[id]? with
      | some c =>
        c.transparentUnion && t.nonAtomic != .composite id &&
          c.members.any fun m => compatibleType s m.type.ty.nonAtomic t.nonAtomic
      | none => false
    | _ => false

/-- The length of the composite of two array types: a known constant size
wins over a variable length one (6.2.7p3). -/
def compLen (n m : ArrayLen) : ArrayLen :=
  match n, m with
  | .fixed _, _ => n
  | _, .fixed _ => m
  | .incomplete, _ => m
  | _, _ => n

open TypeIntern in
mutual
/-- The composite type of two compatible types (C11 6.2.7p3): the first
where the two are equal (`TypeIntern.eqC`, typedef names included), which
is then its own composite (with the qualifiers and typedef names of the
first, and an unprototyped function type without parameters, as the
elaborator builds every one); otherwise of the composites of their
components. The specification, by structural recursion. -/
def compSpecC (a b : CType) : CType :=
  if eqC a b then a else
  match a, b with
  | .pointer p, .pointer q => .pointer (compSpecQ p q)
  | .array e n, .array f m => .array (compSpecQ e f) (compLen n m)
  | .function f, .function g => .function (compSpecF f g)
  | .atomic x sz al, .atomic y _ _ => .atomic (compSpecC x y) sz al
  | a, _ => a
termination_by structural a
def compSpecQ (a b : QualType) : QualType :=
  if eqQ a b then a else
  match a, b with
  | .mk t q w, .mk t' q' w' => .mk (compSpecC t t') (q.withMayAliasOf q') (w <|> w')
termination_by structural a
def compSpecF : FunType → FunType → FunType
  | .mk r ps v p, .mk r' ps' v' p' =>
    match p, p' with
    | true, true => .mk (compSpecQ r r') (compSpecL ps ps') v true
    | true, false => .mk (compSpecQ r r') ps v true
    | false, true => .mk (compSpecQ r r') ps' v' true
    | false, false => .mk (compSpecQ r r') [] false false
termination_by structural f => f
/-- The pairwise composites of two parameter lists (as far as the shorter
goes). -/
def compSpecL : List QualType → List QualType → List QualType
  | a :: as, b :: bs => compSpecQ a b :: compSpecL as bs
  | _, _ => []
termination_by structural l => l
end

/-- The composite of two types and whether they are equal: what the memo
of `compCM` records. -/
def compPair (a b : CType) : CType × Bool := (compSpecC a b, TypeIntern.eqC a b)

theorem compPair_refl (a : CType) : compPair a a = (a, true) := by
  unfold compPair compSpecC; simp [TypeIntern.eqC_refl]

/-- Pairs of types and their composites, by the pair of their addresses
(`PairMemo`). -/
abbrev CompMemo := PairMemo compPair

/-- What the walks of `compCM` return: the memo, and the result. -/
abbrev CompRes {γ : Type} (x : γ) := PairRes compPair x

/-- `new`, or `old` where the component `x` of `new` is the component `p`
of `old` in memory (`Ast.preferOld`): a composite type that is the first
of the two types keeps its nodes, so that the memos of nodes that have the
first type's (the checker's, the JSON encoder's) have the composite's. -/
@[inline] def keepC {α : Type} (x p : CType) (old new : α) (h : x = p → old = new) : α :=
  preferOld withPtrEq (fun _ _ _ _ => rfl) CType.beqS CType.beqS_iff x p old new h
@[inline] def keepQ {α : Type} (x p : QualType) (old new : α) (h : x = p → old = new) : α :=
  preferOld withPtrEq (fun _ _ _ _ => rfl) QualType.beqS QualType.beqS_iff x p old new h
@[inline] def keepF {α : Type} (x p : FunType) (old new : α) (h : x = p → old = new) : α :=
  preferOld withPtrEq (fun _ _ _ _ => rfl) FunType.beqS FunType.beqS_iff x p old new h
@[inline] def keepL {α : Type} (x p : List QualType) (old new : α) (h : x = p → old = new) : α :=
  preferOld withPtrEq (fun _ _ _ _ => rfl) QualType.beqListS QualType.beqListS_iff x p old new h

theorem keepC_eq {α : Type} (x p : CType) (old new : α) (h : x = p → old = new) :
    keepC x p old new h = new := preferOld_eq ..
theorem keepQ_eq {α : Type} (x p : QualType) (old new : α) (h : x = p → old = new) :
    keepQ x p old new h = new := preferOld_eq ..
theorem keepF_eq {α : Type} (x p : FunType) (old new : α) (h : x = p → old = new) :
    keepF x p old new h = new := preferOld_eq ..
theorem keepL_eq {α : Type} (x p : List QualType) (old new : α) (h : x = p → old = new) :
    keepL x p old new h = new := preferOld_eq ..

open TypeIntern in
/-- One level of a qualified type, from the composite of the unqualified
types `x`. -/
@[inline] def compQStep (a b : QualType) (x : CType × Bool)
    (hx : x = compPair a.ty b.ty) : { r : QualType × Bool // r = (compSpecQ a b, eqQ a b) } :=
  match ha : a, b with
  | .mk t q w, .mk t' q' w' =>
    let e := x.2 && decide (q = q') && decide (w = w')
    if he : e = true then
      ⟨(a, true), by
        simp only [e, hx, compPair, Bool.and_eq_true, decide_eq_true_eq, QualType.ty] at he
        simp [compSpecQ, eqQ, he, ha]⟩
    else
      let n : QualType := .mk x.1 (q.withMayAliasOf q') (w <|> w')
      let r := if hw : (w <|> w') = w ∧ q.withMayAliasOf q' = q then
          keepC x.1 t a n (by intro h; rw [ha]; simp [n, h, hw.1, hw.2])
        else n
      have hr : r = n := by simp only [r]; split <;> simp [keepC_eq]
      ⟨(r, false), by
        simp only [e, hx, compPair, QualType.ty] at he
        have : eqQ (.mk t q w) (.mk t' q' w') = false := by simpa [eqQ] using he
        simp [hr, n, compSpecQ, this, hx, compPair, QualType.ty]⟩

/-- The composite of two function types, from the composite `x` of their
return types and `l` of their parameter lists, the first `f` and the
second's parameters, variadicity and prototype `ps'`, `v'` and `p'`. -/
def compFNew : FunType → QualType → List QualType → List QualType → Bool → Bool → FunType
  | .mk _ ps v p, x, l, ps', v', p' =>
    match p, p' with
    | true, true => .mk x l v true
    | true, false => .mk x ps v true
    | false, true => .mk x ps' v' true
    | false, false => .mk x [] false false

/-- `compFNew`, as `f` itself, with its nodes, where it is `f`. -/
@[inline] def compFKeep (f : FunType) (x : QualType) (l ps' : List QualType) (v' p' : Bool) :
    { r : FunType // r = compFNew f x l ps' v' p' } :=
  match hf : f, p' with
  | .mk r ps v true, true =>
    ⟨keepQ x r (keepL l ps f (.mk r l v true) (by intro e; rw [hf, e]))
      (.mk x l v true) (by intro e; rw [keepL_eq, e]), by simp [compFNew, keepQ_eq]⟩
  | .mk r ps v true, false =>
    ⟨keepQ x r f (.mk x ps v true) (by intro e; rw [hf, e]), by simp [compFNew, keepQ_eq]⟩
  | .mk _ _ _ false, true => ⟨.mk x ps' v' true, by simp [compFNew]⟩
  | .mk r ps v false, false =>
    if hv : ps = [] ∧ v = false then
      ⟨keepQ x r f (.mk x [] false false) (by intro e; rw [hf, e, hv.1, hv.2]), by
        simp [compFNew, keepQ_eq]⟩
    else ⟨.mk x [] false false, by simp [compFNew]⟩

open TypeIntern in
mutual
/-- `compPair`, with the pointer-equality shortcut at every type
(`PairMemo.sameOr`), and each pair of the components of function types
(`compPartM`) through the memo: the composite of two types built
separately from shared components is built once per pair of their nodes,
and shares its components as they do. A composite that is the first type
is that type, with its nodes (`keepC` and the others). (Each a `partial
def` whose result carries its proof.) -/
partial def compCM (S : Squash CompMemo) (a b : CType) : CompRes (compPair a b) :=
  PairMemo.sameOr (fun a => (a, true)) compPair_refl S a b fun _ =>
    match ha : a, hb : b with
    | .pointer p, .pointer q =>
      let r := compQM S p q
      have h := Prod.ext_iff.1 r.2
      if he : r.1.2.2 = true then
        ⟨(r.1.1, (a, true)), by
          have he : eqQ p q = true := by simpa [h.2] using he
          show (a, true) = compPair _ _
          rw [ha]; unfold compPair compSpecC; simp [eqC, he]⟩
      else
        ⟨(r.1.1, (keepQ r.1.2.1 p a (.pointer r.1.2.1) (by intro e; rw [ha, e]), false)), by
          have he : eqQ p q = false := by simpa [h.2] using he
          show (_, false) = compPair _ _
          unfold compPair compSpecC; simp [keepQ_eq, eqC, he, h.1]⟩
    | .array e n, .array f m =>
      let r := compQM S e f
      have h := Prod.ext_iff.1 r.2
      if he : (r.1.2.2 && decide (n = m)) = true then
        ⟨(r.1.1, (a, true)), by
          have he : (eqQ e f && decide (n = m)) = true := by simpa [h.2] using he
          show (a, true) = compPair _ _
          rw [ha]; unfold compPair compSpecC; simp only [eqC, he]; simp⟩
      else
        let nw : CType := .array r.1.2.1 (compLen n m)
        let res := if hl : compLen n m = n then keepQ r.1.2.1 e a nw (by intro x; rw [ha]; simp [nw, x, hl])
          else nw
        have hres : res = nw := by simp only [res]; split <;> simp [keepQ_eq]
        ⟨(r.1.1, (res, false)), by
          have he : (eqQ e f && decide (n = m)) = false := by simpa [h.2] using he
          show (_, false) = compPair _ _
          rw [hres]; unfold compPair compSpecC; simp only [nw, eqC, he, h.1]; simp⟩
    | .function f, .function g =>
      let r := compFM S f g
      have h := Prod.ext_iff.1 r.2
      if he : r.1.2.2 = true then
        ⟨(r.1.1, (a, true)), by
          have he : eqF f g = true := by simpa [h.2] using he
          show (a, true) = compPair _ _
          rw [ha]; unfold compPair compSpecC; simp [eqC, he]⟩
      else
        ⟨(r.1.1, (keepF r.1.2.1 f a (.function r.1.2.1) (by intro e; rw [ha, e]), false)), by
          have he : eqF f g = false := by simpa [h.2] using he
          show (_, false) = compPair _ _
          unfold compPair compSpecC; simp [keepF_eq, eqC, he, h.1]⟩
    | .atomic x sz al, .atomic y sz' al' =>
      let r := compCM S x y
      have h := Prod.ext_iff.1 r.2
      if he : (r.1.2.2 && decide (sz = sz') && decide (al = al')) = true then
        ⟨(r.1.1, (a, true)), by
          have he : (eqC x y && decide (sz = sz') && decide (al = al')) = true := by
            simpa [compPair, h.2] using he
          show (a, true) = compPair _ _
          rw [ha]; unfold compPair compSpecC; simp only [eqC, he]; simp⟩
      else
        ⟨(r.1.1, (keepC r.1.2.1 x a (.atomic r.1.2.1 sz al) (by intro e; rw [ha, e]), false)), by
          have he : (eqC x y && decide (sz = sz') && decide (al = al')) = false := by
            simpa [compPair, h.2] using he
          have h1 : r.1.2.1 = compSpecC x y := by simpa [compPair] using h.1
          show (_, false) = compPair _ _
          rw [keepC_eq]; unfold compPair compSpecC; simp only [eqC, he, h1]; simp⟩
    | a, b => ⟨(S, compPair a b), rfl⟩

/-- A component of a function type: types without components directly,
others through the memo (the return type and the parameters of one level
of two chains of typedefs built separately are the same pair of nodes). -/
partial def compPartM (S : Squash CompMemo) (a b : CType) : CompRes (compPair a b) :=
  -- A flat type by `compCM` too, not recorded, so that its composite keeps
  -- the first type's nodes where it can (`keepC`), as at every level.
  PairMemo.part (fun a => (a, true)) compPair_refl S a b
    (fun _ => let r := compCM S a b; ⟨r.1.2, r.2⟩) fun S => compCM S a b

partial def compQM (S : Squash CompMemo) (a b : QualType) : CompRes (compSpecQ a b, eqQ a b) :=
  let r := compCM S a.ty b.ty
  let x := compQStep a b r.1.2 r.2
  ⟨(r.1.1, x.1), x.2⟩

/-- `compQM`, of a component of a function type (`compPartM`). -/
partial def compPartQM (S : Squash CompMemo) (a b : QualType) : CompRes (compSpecQ a b, eqQ a b) :=
  let r := compPartM S a.ty b.ty
  let x := compQStep a b r.1.2 r.2
  ⟨(r.1.1, x.1), x.2⟩

partial def compFM (S : Squash CompMemo) (f g : FunType) : CompRes (compSpecF f g, eqF f g) :=
  match f, g with
  | .mk r ps v p, .mk r' ps' v' p' =>
    let x := compPartQM S r r'
    let l := compLM x.1.1 ps ps'
    let res := compFKeep (.mk r ps v p) x.1.2.1 l.1.2.1 ps' v' p'
    ⟨(l.1.1, (res.1, x.1.2.2 && l.1.2.2 && decide (v = v') && decide (p = p'))), by
      have hx := Prod.ext_iff.1 x.2; have hl := Prod.ext_iff.1 l.2
      simp only at hx hl
      rw [res.2]
      cases p <;> cases p' <;> simp [compFNew, compSpecF, eqF, hx.1, hx.2, hl.1, hl.2]⟩

partial def compLM (S : Squash CompMemo) (l l' : List QualType) :
    CompRes (compSpecL l l', eqL l l') :=
  match hl : l, l' with
  | [], [] => ⟨(S, ([], true)), by simp [compSpecL, eqL]⟩
  | a :: as, b :: bs =>
    let x := compPartQM S a b
    let y := compLM x.1.1 as bs
    let n := x.1.2.1 :: y.1.2.1
    -- `l` itself where `n` is `l`, with its nodes.
    let res := keepQ x.1.2.1 a (keepL y.1.2.1 as l (a :: y.1.2.1) (by intro e; rw [hl, e]))
      n (by intro e; rw [keepL_eq]; simp [n, e])
    ⟨(y.1.1, (res, x.1.2.2 && y.1.2.2)), by
      have hx := Prod.ext_iff.1 x.2; have hy := Prod.ext_iff.1 y.2
      simp only at hx hy
      simp [res, n, keepQ_eq, compSpecL, eqL, hx.1, hx.2, hy.1, hy.2]⟩
  | [], _ :: _ => ⟨(S, ([], false)), by simp [compSpecL, eqL]⟩
  | _ :: _, [] => ⟨(S, ([], false)), by simp [compSpecL, eqL]⟩
end

/-- The composite type of two compatible types (C11 6.2.7p3). By the
structural specification, so that the kernel reduces it; the compiled code
computes it by `compCM` (`@[csimp]`), and the others likewise. -/
def compositeType (_s : State) (a b : CType) : CType := compSpecC a b
def compositeQual (_s : State) (a b : QualType) : QualType := compSpecQ a b
def compositeFun (_s : State) (f g : FunType) : FunType := compSpecF f g

def compositeTypeFast (_s : State) (a b : CType) : CType := (compCM default a b).1.2.1
def compositeQualFast (_s : State) (a b : QualType) : QualType := (compQM default a b).1.2.1
def compositeFunFast (_s : State) (f g : FunType) : FunType := (compFM default f g).1.2.1

@[csimp] theorem compositeType_eq_fast : @compositeType = @compositeTypeFast := by
  funext s a b
  have h := Prod.ext_iff.1 (compCM default a b).2
  simp only [compositeType, compositeTypeFast, h.1, compPair]
@[csimp] theorem compositeQual_eq_fast : @compositeQual = @compositeQualFast := by
  funext s a b
  have h := Prod.ext_iff.1 (compQM default a b).2
  simp only [compositeQual, compositeQualFast, h.1]
@[csimp] theorem compositeFun_eq_fast : @compositeFun = @compositeFunFast := by
  funext s f g
  have h := Prod.ext_iff.1 (compFM default f g).2
  simp only [compositeFun, compositeFunFast, h.1]

/-- Whether a prototype agrees with a K&R definition whose parameters have
the promoted types `promoted` (C11 6.7.6.3p15): the same number of
parameters, no ellipsis, and each prototype parameter compatible with the
promoted type. -/
def protoMatchesKr (s : State) (proto : FunType) (promoted : Array QualType) : Bool :=
  !proto.variadic && proto.params.length == promoted.size &&
    (proto.params.zip promoted.toList).all fun (p, q) => compatibleQual s p.unqual q.unqual

/-! ## Printing types, for diagnostics -/

/-- The key of the pointer type a parameter declared with the typedef
`name` of type `t` is adjusted to (`State.adjustedNames`): the name and
the unqualified type of the pointer's pointee, the array's element or the
function. None for a typedef of any other type. -/
def adjustedKey (name : String) (t : QualType) : Option (String × CType) :=
  match t.ty with
  | .array e _ => some (name, e.ty)
  | .function _ => some (name, t.ty)
  | _ => none

/-- `adjustedKey`, recorded. -/
def withAdjusted (m : Std.HashMap String (Array CType)) (name : String) (t : QualType) :
    Std.HashMap String (Array CType) :=
  match adjustedKey name t with
  | some (n, c) =>
    -- Erased before the insertion, so that the array is not copied.
    let cs := m.getD n #[]
    (m.erase n).insert n (cs.push c)
  | none => m

/-- Equality of types: by address first (the pointee of an adjusted
parameter is the typedef's own, as is the type of a use of a typedef),
then `TypeMemo.typeEqDag`, which takes time linear in the nodes of the two
types in memory. -/
def sameCType (a b : CType) : Bool :=
  withPtrEq a b (fun _ => TypeMemo.typeEqDag (.ofType a) (.ofType b))
    (fun h => h ▸ TypeMemo.typeEqDag_refl _)

/-- `a == b` (the typedef names included), as `sameCType`: by address
first, then `TypeMemo.typeEqDag`. The derived `==` walks the two types as
trees, exponentially larger than in memory for a chain of typedefs of
function types (issue #395). -/
def sameQualType (a b : QualType) : Bool :=
  withPtrEq a b (fun _ => TypeMemo.typeEqDag a b) (fun h => h ▸ TypeMemo.typeEqDag_refl _)

theorem sameQualType_eq (a b : QualType) : sameQualType a b = (a == b) := by
  simp only [sameQualType, withPtrEq]
  rw [Bool.eq_iff_iff, TypeMemo.typeEqDag_iff]
  exact (QualType.beqS_iff a b).symm

/-- Whether `adjustedNames` records the typedef `name` with the pointee `c`. -/
def adjustedHas (m : Std.HashMap String (Array CType)) (name : String) (c : CType) : Bool :=
  match m.get? name with
  | some cs => cs.any (sameCType · c)
  | none => false

/-- A type in C syntax, as an abstract declarator wrapped around `inner`
(a declarator, or empty). -/
partial def showQualType (s : State) (q : QualType) (inner : String := "") : String :=
  go q inner false
where
  quals (q : Quals) : String :=
    " ".intercalate ((if q.const then ["const"] else []) ++ (if q.volatile then ["volatile"] else []) ++
      (if q.restrict then ["restrict"] else []))
  elemQuals (q : QualType) : Quals :=
    match q.ty with
    | .array e _ => e.quals.union (elemQuals e)
    | _ => {}
  /-- The typedef name to print for `q`: its own, except on the pointer
  type of a parameter adjusted from the array or function type the name
  denotes (`adjustParam`), which is printed as a pointer, as GCC prints
  it. -/
  shownName (q : QualType) : Option String :=
    match q.written, q.ty with
    | some n, .pointer p =>
      let adjusted (_ : Unit) := adjustedHas s.adjustedNames n p.ty
      -- The typedef `n` in scope, if any, decides: a pointer typedef of
      -- this type is printed by name, and an array or function typedef
      -- this pointer is the adjustment of as a pointer; only one out of
      -- scope, or of another type, leaves it to `adjustedNames`.
      match s.ordinary.find? n with
      | some (.typedef t) =>
        if sameCType t.ty q.ty then some n
        else if (match adjustedKey n t with
            | some (_, c) => sameCType c p.ty
            | none => false) then none
        else if adjusted () then none else some n
      | _ => if adjusted () then none else some n
    | w, _ => w
  withInner (base inner : String) : String :=
    if inner.isEmpty then base else base ++ " " ++ inner
  baseName : CType → String
    | .void => "void"
    | .nullptr => "nullptr_t"
    | .int k => match k with
      | .bool => "_Bool" | .char => "char" | .schar => "signed char"
      | .uchar => "unsigned char" | .short => "short" | .ushort => "unsigned short"
      | .int => "int" | .uint => "unsigned int" | .long => "long"
      | .ulong => "unsigned long" | .llong => "long long" | .ullong => "unsigned long long"
      | .int128 => "__int128" | .uint128 => "unsigned __int128"
      | .bits sg w => s!"{if sg then "" else "unsigned "}{w}-bit integer"
    | .enum id => match s.enums[id]? >>= (·.tag) with
      | some t => s!"enum {t}"
      | none => "enum <anonymous>"
    | .float .float => "float"
    | .float .double => "double"
    | .float .longDouble => "long double"
    | .complex .float => "float _Complex"
    | .complex .double => "double _Complex"
    | .complex .longDouble => "long double _Complex"
    | .composite id => match s.composites[id]? with
      | some c => (if c.isUnion then "union " else "struct ") ++ (c.tag.getD "<anonymous>")
      | none => "struct <unknown>"
    | _ => "?"
  go (q : QualType) (inner : String) (innerIsPtr : Bool) : String :=
    -- An array type written with a typedef name and qualified (`const A`)
    -- carries the qualifiers on its elements.
    let qs := quals (if q.written.isSome then q.quals.union (elemQuals q) else q.quals)
    match shownName q with
    | some n => withInner (if qs.isEmpty then n else qs ++ " " ++ n) inner
    | none =>
      match q.ty with
      | .pointer p =>
        let star := if qs.isEmpty then "*" else "*" ++ qs ++ (if inner.isEmpty then "" else " ")
        go p (star ++ inner) true
      | .array e n =>
        let i := if innerIsPtr then "(" ++ inner ++ ")" else inner
        let len := match n with
          | .fixed k => toString k | .incomplete => "" | .variable _ | .unspecified => "*"
        go e (i ++ "[" ++ len ++ "]") false
      -- A qualified function type, which no declarator spells: its
      -- qualifiers applied to `__typeof__` of the unqualified type.
      | .function f =>
        if !qs.isEmpty then withInner (qs ++ " __typeof__(" ++ go q.unqual "" false ++ ")") inner else
        let i := if innerIsPtr then "(" ++ inner ++ ")" else inner
        let ps := if !f.prototyped then "" else
          if f.params.isEmpty && !f.variadic then "void" else
          ", ".intercalate (f.params.map (go · "" false) ++ (if f.variadic then ["..."] else []))
        go f.ret (i ++ "(" ++ ps ++ ")") false
      | .atomic b _ _ =>
        let base := "_Atomic(" ++ go (.ofType b) "" false ++ ")"
        withInner (if qs.isEmpty then base else qs ++ " " ++ base) inner
      | t => withInner (if qs.isEmpty then baseName t else qs ++ " " ++ baseName t) inner

def showType (q : QualType) : ElabM String := return showQualType (← get) q

/-! ## Read-only placement -/

/-- Whether an object of type `t` is `const` as a whole: the type, or for
an array its element type, is `const`-qualified. A structure whose members
are all `const` does not count, as GCC places it in writable data. -/
partial def isConstObject (t : QualType) : Bool :=
  t.quals.const ||
  match t.ty with
  | .array e _ => isConstObject e
  | _ => false

/-- Whether some part of an object of type `t` (the type, an element or
a member, recursively) has qualifiers satisfying `p`. Each composite is
visited once, so the work is linear in the type's description even when
composites are shared. -/
partial def anyQualPart (s : State) (p : Quals → Bool) (t : QualType) : Bool :=
  (go t |>.run {}).1
where
  go (t : QualType) : StateM (Std.HashSet Nat) Bool := do
    if p t.quals then return true
    match t.ty with
    | .array e _ => go e
    | .composite c =>
      -- A composite seen before had no such part (or the search would
      -- have stopped).
      if (← get).contains c then return false
      modify (·.insert c)
      match s.composites[c]? with
      | some comp => comp.members.anyM fun m => go m.type
      | none => return false
    | _ => return false

/-- Whether any part of an object of type `t` is `volatile`. -/
def hasVolatilePart (s : State) (t : QualType) : Bool := anyQualPart s (·.volatile) t

/-- Whether an object with static storage of type `t` is placed in
read-only storage: every part `const` (C11 6.7.3p4 allows the placement)
and no part `volatile`, whose value may change outside the program (as
GCC, which puts `const volatile` objects in writable data). -/
def isReadOnlyObject (s : State) (t : QualType) : Bool :=
  isConstObject t && !hasVolatilePart s t

end LeanCFrontend.Elab
