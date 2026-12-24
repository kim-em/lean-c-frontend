/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Ast.Expr
import Std.Data.HashMap

/-!
# Programs of the elaborated AST
-/

namespace LeanCFrontend.Ast

/-- Final linkage (C11 6.2.2). -/
inductive Linkage where
  | external
  | internal
  | none
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

inductive StorageDuration where
  | static
  | thread
  | automatic
  /-- Allocated storage; also the storage class of compound literals'
  objects is recorded as automatic or static, never this. -/
  | allocated
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- Whether a translation unit defines an object. -/
inductive DefStatus where
  /-- A definition with an initialiser. -/
  | definition
  /-- A declaration only (`extern` without an initialiser). -/
  | declaration
  /-- One or more tentative definitions and no definition (C11 6.9.2p2):
  a definition with a zero initialiser. -/
  | tentative
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- The scope of a declaration (C11 6.2.1p4). -/
inductive DeclScope where
  | file
  | block
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- The storage-class specifier of a declaration of an object or function,
as written (C11 6.7.1): `extern`, `static` or none (`_Thread_local` and C23
`constexpr` are not recorded here). -/
inductive DeclStorage where
  | none
  | «extern»
  | «static»
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- The typedef names one declaration of an object or function was written
with (`DeclLoc.spelling`; `docs/AST.md`, *Typedef names*): the outermost
typedef name of each type it writes, as `QualType.written` gives it. -/
structure Spelling where
  /-- For an object, the outermost typedef name of its declared type
  (as completed by an initialiser, `int a[] = {1, 2}`); for a function, that of its
  function type when the declarator is just a typedef name of function
  type (`F f;`), else none. -/
  type : Option String := none
  /-- For a function, the outermost typedef name of its result type. -/
  ret : Option String := none
  /-- For a function declared with a prototype, that of each parameter, as
  written before the adjustment (`typedef int A[4]; void f(A a);` gives
  `A`); empty when none of them has one, and for a declaration without a
  prototype. -/
  params : Array (Option String) := #[]
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

namespace Spelling
/-- The spelling of a declaration of an object of declared type `t`. -/
def ofObject (t : QualType) : Spelling := { type := t.written }
/-- The spelling of a declaration of a function of type `ft`, declared
through the typedef name `written` (`F f;`), if any. Unnamed parameters
leave `params` empty. -/
def ofFunction (ft : FunType) (written : Option String := none) : Spelling :=
  let ps := ft.params.toArray.map (·.written)
  { type := written, ret := ft.ret.written, params := if ps.all (·.isNone) then #[] else ps }
end Spelling

/-- How a declaration's system-header context was decided
(`DeclProvenance.system`). -/
inductive SysOrigin where
  /-- By the built-in preprocessor, from the include context of the file
  being read at the identifier's expansion site. -/
  | «include»
  /-- From the line markers of the preprocessed text (the external
  preprocessor). -/
  | marker
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- Where one declaration of an object or function comes from (#194;
`docs/AST.md`, *Declaration provenance*). Its presumed file and line are
those of `DeclLoc.loc`, the position of its identifier; for an identifier
produced by macro replacement, that of the outermost invocation, its
*expansion site*. -/
structure DeclProvenance where
  /-- The expansion site is in system-header context. With the built-in
  preprocessor (`origin` `include`), the file being read there is a system
  header by its include context: found through a system directory of the
  search list, a quoted include of a sibling of a system header, or after
  `#pragma GCC system_header` or a line marker with flag 3 in it; a header
  found through `-I` is not one otherwise. With the external one (`origin`
  `marker`), the last line marker before the identifier has flag 3. This is
  not the token's own system-header flag, which follows its spelling: an
  identifier spelled in a system header's macro and expanded in a program's
  file is not in system-header context on the built-in route. -/
  system : Bool
  origin : SysOrigin
  /-- The SHA-256 of the bytes of the physical file being read at the
  expansion site, whatever `#line` says, as 64 lower-case hexadecimal
  digits; none when the route has no bytes for it (the external
  preprocessor, the standard input). -/
  sha256 : Option String := none
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- One declaration of an object or function (`GlobalVar.declLocs`,
`FunctionDecl.declLocs`), with the facts that decide its linkage and
definition status (C11 6.2.2, 6.9.2). -/
structure DeclLoc where
  /-- The position of the declarator's identifier. -/
  loc : SrcPos
  scope : DeclScope
  /-- What this declaration alone is: a definition (with an initialiser or
  a body, or an alias), a tentative definition (6.9.2p2: an object at file
  scope, without an initialiser, with `static` or no storage-class
  specifier) or a declaration only. The entity's own `status` (or
  `definition`) combines those of all its declarations. -/
  status : DefStatus
  storage : DeclStorage
  /-- An implicit declaration of a function at a call (C90 6.3.2.2, kept by
  GCC): nothing is written, so it is a `declaration` with no storage-class
  specifier, at the called identifier; at block scope, or at file scope
  for a call in a type there (`__typeof__(f()) x;`, with `-fpermissive`). -/
  implicit : Bool := false
  /-- The alignment this declaration specifies with `_Alignas` (C11 6.7.5,
  C23's `alignas` too), the largest of its alignment specifiers
  (6.7.5p6), with `_Alignas(type)` giving the type's alignment; none
  without one, and for `_Alignas(0)` alone, which has no effect. Always
  none for a function (6.7.5p2). C11 6.7.5p7 requires the declarations of
  an object to specify equivalent alignments with it, where they have
  one. Kept apart from `GlobalVar.align`, the effective alignment, and
  `GlobalVar.explicitAlign`, the largest over all declarations (#111). -/
  alignas : Option Nat := none
  /-- The alignment this declaration specifies with GCC's `aligned`
  attribute on the declared entity (`__attribute__((aligned(N)))`,
  `[[gnu::aligned(N)]]`), the largest of those it has (`aligned` without
  an argument is the target's largest alignment, 16 on x86-64 and
  AArch64); none without one. An aligned typedef in the type is not one
  (`Quals.align`). Unlike `alignas`, GCC treats this as a minimum, so
  declarations of one object may differ in it. -/
  gnuAligned : Option Nat := none
  /-- The typedef names this declaration was written with. Each
  declaration keeps its own; the entity's type has those of its definition,
  or else of its first declaration (`docs/AST.md`, *Typedef names*). -/
  spelling : Spelling := {}
  /-- Where this declaration comes from (#194): set by typing as it
  declares it, from the preprocessor's record of the identifier's token
  (`Elab.DeclSource`, which the frontend's entry points give); none where
  no token gave it (an elaborator run on a tree without the tokens). -/
  provenance : Option DeclProvenance := none
  /-- Where its identifier's scope begins (C11 6.2.1p7, #117): the
  position of the last token of the declarator that declares it (the
  whole declarator, of an init-declarator or of a function definition);
  the scope begins just after it, so in `extern int x[sizeof x];` the `x`
  of `sizeof x` is not in this declaration's scope. None for an implicit
  declaration (no declarator declares it), and where no token gave it (an
  elaborator run on a tree without the tokens). Set by typing as it
  declares it (`Elab.declaredAt`). -/
  scopeStart : Option SrcPos := none
  /-- For a declaration at block scope, where its identifier's scope ends
  (C11 6.2.1p4, #117): the position of the last token of the innermost
  block that contains the identifier (6.8.2p2, 6.8.4p3, 6.8.5p5), the `}`
  of a compound statement, or the last token of a selection or iteration
  statement or of one of their sub-statements. A reference (an expression)
  whose `loc` is after `scopeStart` and not after this one, in the order
  of the translation unit (`SectionIndex.key`, which compares offsets in
  one file), is in the declaration's scope, unless an inner declaration
  hides it. So
  a reference after the block to an object that a block-scope `extern`
  redeclares resolves to another declaration again. Set by typing as it
  declares it, from the block being typed (`Elab.Scope.blockLast`);
  always none at file scope and for an implicit declaration of a
  function, whose binding is at file scope as in GCC (`implicit`; its
  scope begins at the call), and none where no token gave it. -/
  scopeEnd : Option SrcPos := none
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- What a translation unit provides for a function (C11 6.7.4). -/
inductive FunctionDef where
  /-- No definition in this translation unit. -/
  | none
  /-- An external definition. -/
  | external
  /-- An inline definition only: no symbol is emitted; calls may use it or
  an external definition from another translation unit (6.7.4p7). -/
  | inlineOnly
  /-- A definition with internal linkage. -/
  | internal
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

inductive Visibility where
  | default | hidden | protectedVis | internalVis
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

inductive TlsModel where
  | globalDynamic | localDynamic | initialExec | localExec
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- Symbol attributes, from `__attribute__`. -/
structure SymbolAttrs where
  sectionName : Option String := none
  aliasOf : Option String := none
  weak : Bool := false
  visibility : Option Visibility := none
  used : Bool := false
  deriving DecidableEq, Repr, Inhabited, BEq

/-- A typed, designator-free initialiser of an object with static or thread
storage duration. It follows the object's type. -/
inductive StaticInit where
  /-- A scalar: an arithmetic constant expression, or an address constant
  (`&x`, `&a[3]`, `&s.f`, a function designator, a string literal, plus
  or minus an integer constant), converted to the object's type. -/
  | scalar (e : Expr)
  /-- An array: one initialiser per element, every element present. -/
  | array (elems : Array StaticInit)
  /-- A character array initialised from a string literal: its code units,
  the remaining elements being zero (C11 6.7.9p14). -/
  | string (units : Array Nat)
  /-- A structure: one initialiser per member of the composite, in member
  order; unnamed bit-fields get `zero`. -/
  | struct (members : Array StaticInit)
  /-- A union: the member initialised, by index, and its initialiser. -/
  | union (index : Nat) (init : StaticInit)
  /-- Zero initialisation of the whole subobject (C11 6.7.9p10). -/
  | zero
  deriving Repr, Inhabited, BEq

/-- The functions, by symbol, whose labels a static initialiser takes the
address of (`ExprNode.labelAddr`), onto `acc`, each once. -/
partial def StaticInit.labelFunctions (acc : Array String) : StaticInit → Array String
  | .scalar e => foldE (fun a x => match x.node with
      | .labelAddr f _ => if a.contains f then a else a.push f
      | _ => a) (fun a _ => a) acc e
  | .array es | .struct es => es.foldl StaticInit.labelFunctions acc
  | .union _ v => StaticInit.labelFunctions acc v
  | _ => acc

/-- One item of a flattened static initialiser. Items are laid out
consecutively from offset 0, and together cover the object exactly,
padding included. -/
inductive DataItem where
  /-- A run of zero bytes. Consecutive runs are always merged. -/
  | zeros (n : Nat)
  /-- An integer of `width` bytes (1, 2, 4 or 8), little-endian; `value` is
  below `2 ^ (8 * width)`. -/
  | int (width : Nat) (value : Nat)
  /-- A binary32 bit pattern. -/
  | float32 (bits : BitVec 32)
  /-- A binary64 bit pattern. -/
  | float64 (bits : BitVec 64)
  /-- An x87 80-bit extended bit pattern (`FloatBits.x87Extended`), as a
  `long double` object holds it: 16 bytes, the 10 bytes of the pattern,
  little-endian, then 6 zero bytes (the padding of the 16-byte slot, part
  of the item). -/
  | float80 (bits : BitVec 80)
  /-- A binary128 bit pattern (16 bytes, little-endian). -/
  | float128 (bits : BitVec 128)
  /-- The address of `symbol` plus `offset` bytes, as an 8-byte pointer. -/
  | addr (symbol : String) (offset : Int)
  /-- The address of the label `label` of the function whose symbol is
  `function` (`ExprNode.labelAddr`), as an 8-byte pointer. -/
  | labelAddr (function : String) (label : String)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The initialiser of a defined object, in both forms; the checker
verifies that they agree. -/
structure GlobalInit where
  typed : StaticInit
  flat : Array DataItem
  /-- Where the folding of the initialiser first evaluated a floating
  operation whose result C does not fix (more than one result permitted:
  an operation that is not exact with an operand that is a signalling NaN
  or a NaN result, `FloatBits.isFree`), as in `static double x = 0.0 /
  0.0;`; `none` if it evaluated none. The folded value is the one GCC's
  folding gives, but a compiler may give another (`docs/INTERP.md`, *Free
  floating results*). -/
  freeFloat : Option SrcPos := none
  /-- The number of elements of the object's flexible array member that
  the initialiser gives (GCC's static initialisation of a flexible array
  member, a GNU extension, #214): 0 for every other object. When it is
  nonzero, the object is a structure whose last member is a flexible array
  member `T m[]`, `typed` gives that member as an array or string of
  exactly `flexCount` elements, and the object's extent, which `flat`
  covers, is `sizeof` the structure plus `flexCount * sizeof(T)`, as GCC
  lays it out (the size of its symbol), not `sizeof` the type. -/
  flexCount : Nat := 0
  deriving Repr, Inhabited, BEq

/-- An object with static or thread storage duration. -/
structure GlobalVar where
  /-- The C identifier, or a fresh name for lifted objects. -/
  name : String
  /-- The symbol name: `name`, or the `__asm__` label. -/
  symbol : String
  type : QualType
  linkage : Linkage
  status : DefStatus
  threadLocal : Bool
  tlsModel : Option TlsModel := none
  /-- Alignment in bytes. -/
  align : Nat
  /-- The alignment its declarations give the object explicitly, with
  `_Alignas` (C11 6.7.5; `_Alignas(0)` gives none) or GCC's `aligned`
  attribute on the object (the largest, over all of them), even when it is
  the alignment the object would have anyway (`_Alignas(16) char g[16];`
  on x86-64); none without one. An aligned typedef in the type is not one
  (`Quals.align`). -/
  explicitAlign : Option Nat := none
  attrs : SymbolAttrs := {}
  /-- The initialiser, for a definition (`status = .definition`); a
  tentative definition is zero-initialised and has none. -/
  init : Option GlobalInit := none
  /-- Whether the object is read-only, so it can be placed in a read-only
  section: its type (or, for an array, its element type) is
  `const`-qualified and no part of it is `volatile`. -/
  readOnly : Bool := false
  loc : SrcPos
  /-- Where GCC (at `-O0`) outputs the object among the file-scope `asm`
  statements and the function definitions, when that is not `loc`: at its
  first declaration that is a definition (tentative or not), is of a
  thread-local object, or has the `section` attribute. A declaration at
  block scope stands for the function definition it is in (the object is
  output before that function). -/
  outputLoc : Option SrcPos := none
  /-- All its declarations, definitions included, in source order, with
  their positions (that of `loc` among them, and that of `outputLoc` unless
  it is a function definition's, for a declaration at block scope), scopes,
  own definition status and storage-class specifiers; none for an object
  the program does not declare (a compound literal). Redeclarations in
  unselected `_Generic` associations count. A block-scope `static` object
  (no linkage) has its one declaration. -/
  declLocs : Array DeclLoc := #[]
  /-- Whether the object is a common symbol (GCC's `common` attribute; GCC
  manual, *Common Variable Attributes*): an external tentative definition
  (`status = .tentative`), not thread-local, weak or in a named section,
  whose last tentative definition has the attribute, or, with `-fcommon`
  (`Options.fcommon`), does not have `nocommon`. The linker merges the
  common symbols of one name with each other, keeping the largest size and
  alignment, and with a definition of it, which prevails. Any other
  tentative definition is an ordinary definition. -/
  common : Bool := false
  /-- Whether the object is an external tentative definition, not
  thread-local, weak or in a named section, whose last tentative
  definition has the attribute `nocommon` (not ignored): an ordinary
  definition with and without `-fcommon`. Never with `common`. -/
  nocommon : Bool := false
  /-- For an object whose initialiser takes the address of a label
  (`ExprNode.labelAddr`, GNU `&&L`; `docs/AST.md`, *Labels as values*): the
  C name (`FunctionDecl.name`) of the function definition whose block
  declares it, a lifted block-scope `static` (no linkage); none for every
  other object. -/
  labelOwner : Option String := none
  /-- The symbol attributes of this C identifier's own declarations, when
  they are not `attrs`. An entry of `Program.globals` whose symbol other C
  identifiers share (`Program.sharedGlobals`) has the symbol's attributes
  as `attrs`, which may come from another of the names or lack some of its
  own (`docs/AST.md`, *Objects*); absent otherwise. -/
  ownAttrs : Option SymbolAttrs := none
  deriving Repr, Inhabited, BEq

/-- The outermost array bound of a definition's parameter declared as an
array, which the adjustment to a pointer drops (C11 6.7.6.3p7). -/
structure OuterBound where
  /-- The length: `fixed n` for an integer constant expression `n`, or
  `variable b` for any other size expression, whose value the body's entry
  sets into the hidden bound `b` with a `vlaBound` (so a value that is not
  positive is undefined, 6.7.6.2p5). Never `incomplete` or `unspecified`
  (`Check.outerBoundOK`). -/
  len : ArrayLen
  /-- Declared `T a[static n]`: a call is undefined unless the argument
  points to the first element of an array of at least `n` elements
  (6.7.6.3p7; the interpreter checks it on entry, `ub static-array`). The
  pointee is then a type that can be an array element
  (`Check.outerBoundOK`). Without `static`, the length is only the
  programmer's statement. -/
  static : Bool := false
  deriving Repr, Inhabited, BEq

/-- A parameter of a function definition. -/
structure Param where
  /-- The parameter as an object of the body, with its declared type. -/
  var : LocalVar
  /-- The type the caller passes. It is the declared type, except for a
  K&R definition, where it is the promoted type (C11 6.5.2.2p6); the value
  is converted, as if by assignment, to the declared type at entry. -/
  incoming : QualType
  /-- That conversion, a floating-point operation (`double` to `float`), is
  in the scope of `#pragma STDC FENV_ACCESS ON`: it rounds in the dynamic
  mode and raises its exceptions (`docs/AST.md`, *The floating-point
  environment*). -/
  fenvAccess : Bool := false
  /-- The outermost array bound the adjustment drops, for a parameter
  declared as an array with a length (`T a[n]`, `T a[static n]`, `T
  a[3][m]`; C11 6.7.6.3p7): none for `T a[]` and for a parameter not
  declared as an array (`docs/AST.md`, *Function bodies*). -/
  outerBound : Option OuterBound := none
  deriving Repr, Inhabited, BEq

/-- The body of a function definition. -/
structure FunctionBody where
  params : Array Param
  /-- Every other automatic object of the function, with a unique name:
  block-scope objects and block-scope compound literals. -/
  locals : Array LocalVar
  /-- Whether the definition is K&R style (an identifier list). -/
  knr : Bool := false
  /-- The body, a `block` statement. -/
  body : Stmt
  deriving Repr, Inhabited, BEq

/-- A function declared or defined in the translation unit. -/
structure FunctionDecl where
  name : String
  symbol : String
  type : FunType
  linkage : Linkage
  definition : FunctionDef
  isInline : Bool
  noreturn : Bool
  /-- `always_inline` and `noinline`, passed through as hints. -/
  alwaysInline : Bool := false
  noinline : Bool := false
  attrs : SymbolAttrs := {}
  /-- The body, when this translation unit defines the function. -/
  body : Option FunctionBody := none
  /-- The alignment of the function's code requested with
  `__attribute__((aligned(N)))`, in bytes (the largest, over its
  declarations), if any. -/
  align : Option Nat := none
  loc : SrcPos
  /-- Where GCC (at `-O0`) outputs a defined function among the file-scope
  `asm` statements and the objects, when that is not `loc`: at its first
  declaration that is the definition or has the `section` attribute. -/
  outputLoc : Option SrcPos := none
  /-- All its declarations, the definition included, in source order, with
  their positions (those of `loc` and `outputLoc` among them), scopes, own
  definition status (`definition` for the one with the body or an alias,
  else `declaration`) and storage-class specifiers, and an implicit
  declaration at the call (`DeclLoc.implicit`); none for a function the
  program does not declare (a libatomic function an atomic operation
  calls). Redeclarations in unselected `_Generic` associations count. -/
  declLocs : Array DeclLoc := #[]
  /-- As `GlobalVar.ownAttrs`: this C identifier's own symbol attributes,
  when they are not `attrs`, the symbol's (`Program.sharedFunctions`). -/
  ownAttrs : Option SymbolAttrs := none
  /-- The qualifiers (`const`, `volatile`) of the function type the function
  is declared with, merged over its declarations (`const FT f;`, with `FT`
  a typedef of a function type, or `const __typeof__(g) f;`): C17 6.7.3p9
  leaves such a type undefined; GCC reads `const` as
  `__attribute__((const))` and `volatile` as `__attribute__((noreturn))`.
  `type` is the unqualified function type (docs/AST.md, *Qualified
  function types*; #384). -/
  typeQuals : Quals := {}
  deriving Repr, Inhabited, BEq

/-- An anonymous read-only array object holding a string literal. -/
structure StringData where
  symbol : String
  /-- The element type: `char`, `unsigned char` (C23 `u8`), or the types of
  `char16_t`, `char32_t` and `wchar_t`. -/
  elem : IntKind
  /-- The code units, including the terminating null. -/
  units : Array Nat
  /-- The array is a function's predefined identifier `__func__` (C11
  6.4.2.2p1; GCC's `__FUNCTION__` and `__PRETTY_FUNCTION__` name it too):
  `static const char __func__[] = "name";`, one per function that uses
  it. Every `stringLit` of this symbol is a use of `__func__`. -/
  func : Bool := false
  deriving Repr, Inhabited, BEq, DecidableEq

/-- A file-scope basic `asm` (GNU extension): assembler text emitted at
file scope, passed through as written. -/
structure FileAsm where
  /-- As `AsmInfo.template`. -/
  template : String
  /-- As `AsmInfo.bytes`: the bytes when they are not UTF-8. -/
  bytes : Option (Array UInt8) := none
  loc : SrcPos
  deriving Repr, Inhabited, BEq

/-- An elaborated translation unit. -/
structure Program where
  /-- The `Target` the program was elaborated for, by name. -/
  target : String
  composites : Array Composite
  enums : Array EnumInfo
  globals : Array GlobalVar
  functions : Array FunctionDecl
  strings : Array StringData
  /-- The file-scope typedef names and the types they denote, by name. A
  backend needs none of them (types are expanded); they let tools name the
  types, untagged ones included. -/
  typedefs : Array (String × QualType) := #[]
  /-- The file-scope `asm` statements, in source order (which is their order
  in the output; their position relative to functions and objects is not
  fixed). -/
  fileAsms : Array FileAsm := #[]
  /-- The embedder builtins the program was elaborated with (`Env.builtins`),
  which its `ExprNode.builtin .embedder` nodes name. -/
  builtins : Array BuiltinDecl := #[]
  /-- The pragmas outside function bodies (between external declarations,
  or inside one, such as among the members of a structure), in source
  order. Their positions place them among the declarations, as for
  `fileAsms`. The pragmas inside function bodies are `Stmt.pragma`
  statements. -/
  pragmas : Array Pragma := #[]
  /-- The other C identifiers of the objects of `globals`: each C
  identifier with linkage is one entity, with its own type, attributes and
  declarations, but `__asm__` labels can make several share one symbol
  (glibc's `__REDIRECT`). `globals` has one entry per symbol, the one that
  defines it, or else the first declared; the others are here, in the order
  of their first declarations, each with that entry's `symbol`, its own
  `attrs` (and `status`, always `declaration`), and no initialiser. -/
  sharedGlobals : Array GlobalVar := #[]
  /-- The other C identifiers of the functions of `functions`, as
  `sharedGlobals`: each with that entry's `symbol` and its own type,
  `isInline`, `noreturn`, `attrs` and declarations. One that is an inline
  definition (`inlineOnly`) has its body, which a call of it may use (C11
  6.7.4p7), while the entry of `functions` is the symbol's external
  definition. -/
  sharedFunctions : Array FunctionDecl := #[]
  /-- The symbol of every object and function with external linkage that
  the unit uses in the sense of C11 6.9p5 (C23 6.9.1p5), each once, sorted
  (by code point): what the program must define exactly once somewhere
  (`docs/AST.md`, *Used external identifiers*). A use is the identifier
  in an expression, whether or not the AST keeps the reference: constant
  folding drops some (`0 && &x` in a static initialiser), and so do the
  operands that are typed but not evaluated (a generic selection's
  controlling expression and other associations, the operand of
  `__builtin_constant_p`, the types of `__builtin_types_compatible_p`).
  Not uses: what is part of the operand of `sizeof` or `_Alignof` (and
  GNU `__alignof__`) whose result is an integer constant, or of `typeof`
  (and GNU `__typeof__`, in every dialect) whose result is not variably
  modified; and in C23 (`c23`, `gnu23`), what is part of a generic
  selection's controlling expression or of the expression of one of its
  associations other than the selected one (not its type name). Functions the frontend calls on the program's
  behalf, which no identifier names (the `libatomic` functions, the C
  library functions of builtins), are not listed unless the program
  names them too. The link check reads it (`Link.checkUses`). -/
  usedExternals : Array String := #[]
  /-- The order of the translation unit's positions (#402): its runs of
  consecutive tokens of one presumed file, in order, each as the file and
  the offset (`SrcPos.offset`) of its first token. A position's offset
  counts bytes of its file's text only, so it orders the positions of one
  file; positions of different files are ordered by their sections
  (`SectionIndex.key`). Lexing gives them (`Syntax.sectionsOf`); a program
  elaborated without its tokens has none, and its positions are then
  ordered by offset alone. Nothing else depends on them: `WellTyped` and
  the checker do not read them, and a program extends another
  (`Check.Extends`) whatever their sections. -/
  sections : Array (String × Nat) := #[]
  deriving Repr, Inhabited, BEq

/-- The sections of a program (`Program.sections`) by file, to order its
positions: for each file, its sections' first offsets and indices, in
order. -/
structure SectionIndex where
  byFile : Std.HashMap String (Array (Nat × Nat)) := {}
  deriving Inhabited

/-- The index of the sections `secs`. -/
def SectionIndex.of (secs : Array (String × Nat)) : SectionIndex := Id.run do
  let mut m : Std.HashMap String (Array (Nat × Nat)) := {}
  for h : k in [0:secs.size] do
    let (f, o) := secs[k]
    let a := (m.get? f).getD #[]
    m := m.erase f
    m := m.insert f (a.push (o, k))
  return { byFile := m }

/-- The section of the position `p`: the last section of its file that
starts at or before its offset (or the file's first section, for an
offset before it); none when its file has none. -/
def SectionIndex.section? (x : SectionIndex) (p : SrcPos) : Option Nat := do
  let a ← x.byFile.get? p.file
  -- The number of sections of the file that start at or before the offset:
  -- `lo`, with `a[i].1 ≤ p.offset` for `i < lo` and not for `i ≥ hi`.
  let (lo, _) := Id.run do
    let mut lo := 0
    let mut hi := a.size
    for _ in [0:a.size.log2 + 2] do
      if lo < hi then
        let mid := (lo + hi) / 2
        if (a[mid]?.map (·.1)).getD 0 ≤ p.offset then lo := mid + 1 else hi := mid
    return (lo, hi)
  return (a[lo - 1]?.map (·.2)).getD ((a[0]?.map (·.2)).getD 0)

/-- The section of the position `p` (`SectionIndex.section?`), 0 when its
file has none. -/
def SectionIndex.section (x : SectionIndex) (p : SrcPos) : Nat := (x.section? p).getD 0

/-- A place in the order of a translation unit (`SectionIndex.key`): a
section, then an offset, compared in that order. -/
structure UnitPlace where
  sec : Nat := 0
  offset : Nat := 0
  deriving BEq, Ord, Inhabited, Repr

instance : LT UnitPlace := ltOfOrd
instance : LE UnitPlace := leOfOrd

/-- The place of the position `p` in the order of the translation unit:
its section (`SectionIndex.section`), then its offset. The positions of
one file compare as their offsets; those of tokens compare as the tokens'
places in the preprocessed unit. -/
def SectionIndex.key (x : SectionIndex) (p : SrcPos) : UnitPlace :=
  { sec := x.section p, offset := p.offset }

/-- Whether the positions `a` and `b` have an order in the unit: in one
file, by their offsets; in two, when both files have sections. A program
without sections, as after linking (`Link.link`), orders only the
positions of one file. -/
def SectionIndex.ordered (x : SectionIndex) (a b : SrcPos) : Bool :=
  a.file == b.file || (x.byFile.contains a.file && x.byFile.contains b.file)

/-- `a` is at or before `b` in the order of the unit (`SectionIndex.key`;
in one file, by offset). -/
def SectionIndex.le (x : SectionIndex) (a b : SrcPos) : Bool :=
  if a.file == b.file then a.offset ≤ b.offset else decide (x.key a ≤ x.key b)

/-- `a` is before `b` in the order of the unit (`SectionIndex.key`; in one
file, by offset). -/
def SectionIndex.lt (x : SectionIndex) (a b : SrcPos) : Bool :=
  if a.file == b.file then a.offset < b.offset else decide (x.key a < x.key b)

/-- Why `secs` are not the sections of a unit, if they are not: the starts
of each file's sections increase strictly (its offsets do, through the
unit), and two consecutive sections are of two files. -/
def sectionsError? (secs : Array (String × Nat)) : Option String := Id.run do
  let mut last : Std.HashMap String Nat := {}
  for h : k in [0:secs.size] do
    let (f, o) := secs[k]
    if let some (g, _) := secs[k - 1]? then
      if 0 < k && g == f then
        return some s!"sections {k - 1} and {k} are of the same file"
    if let some o' := last.get? f then
      if o ≤ o' then
        return some s!"section {k} starts at offset {o}, not after the start {o'} of an earlier section of its file"
    last := last.insert f o
  return none

/-- The index of the program's sections (`Program.sections`). -/
def Program.sectionIndex (p : Program) : SectionIndex := .of p.sections

/-- Whether the composite entries `i` and `j` of a table are linked as
compatible types of separate translation units (`Program.linkedTagCompat`):
one lists the other among its `linkedForward` or `linkedCompatible`
entries. -/
def linkedRel (cs : Array Composite) (i j : Nat) : Bool :=
  match cs[i]?, cs[j]? with
  | some c, some d =>
    c.linkedForward.contains j || d.linkedForward.contains i ||
      c.linkedCompatible.contains j || d.linkedCompatible.contains i
  | _, _ => false

/-- Whether the composite entries `i` and `j` of a linked program are
compatible as types of separate translation units although they are not
the same entry: one stands for forward declarations linked with several
completions of its tag in other units, and the other is one of those
completions (`Composite.linkedForward`); or both are complete, and one
lists the other as a definition of another unit compatible with its own
though not the same type (`Composite.linkedCompatible`, decision 95a).
Always false for a program of one translation unit, whose lists are
empty. -/
def Program.linkedTagCompat (p : Program) (i j : Nat) : Bool :=
  linkedRel p.composites i j

/-- Whether the default argument promotions (C11 6.5.2.2p6) leave a type
unchanged (for an atomic type, its base), with the compatible integer
types of the enums `es` (`linkedCompatC`). -/
def linkPromotionInvariant (es : Array EnumInfo) : CType → Bool
  | .float .float => false
  | .atomic b _ _ => linkPromotionInvariant es b
  | .int k => !(k matches .bool | .char | .schar | .uchar | .short | .ushort)
  | .enum id => match es[id]? with
    | some e => !(e.compatible matches .bool | .char | .schar | .uchar | .short | .ushort)
    | none => true
  | _ => true

/-- Whether an array length is a constant (`ArrayLen.fixed`). -/
def ArrayLen.isFixedLen : ArrayLen → Bool
  | .fixed _ => true
  | _ => false

mutual
/-- The compatibility of the types of two members of composites that a
linked table relates (C11 6.2.7p1, `linkedPairError?`), with the composites
`rel` relates and the compatible integer types of the enums `es`: as
`Check.Compatible`, of the enumerated type and its compatible integer type
(6.7.2.2p4), pointers to compatible, identically qualified types, arrays
whose lengths agree when both are constants (6.7.6.2p6), functions whose
parameters agree as 6.7.6.3p15 requires, atomic versions of compatible
types, and two composites that are one entry or that `rel` relates. The
specification, by structural recursion; `linkedCompatCM` decides it. -/
def linkedCompatC (es : Array EnumInfo) (rel : Nat → Nat → Bool) : CType → CType → Bool
  | .enum e, .int k | .int k, .enum e => (es[e]?.map (·.compatible)) == some k
  | .pointer a, .pointer b => linkedCompatQ es rel a b
  | .array a n, .array b m =>
    linkedCompatQ es rel a b && (n == m || !n.isFixedLen || !m.isFixedLen)
  | .function f, .function g => linkedCompatF es rel f g
  | .composite i, .composite j => i == j || rel i j
  | .atomic a _ _, .atomic b _ _ => linkedCompatC es rel a b
  | a, b => a.same b
termination_by structural a => a
def linkedCompatQ (es : Array EnumInfo) (rel : Nat → Nat → Bool) : QualType → QualType → Bool
  | .mk t q _, .mk t' q' _ => q.cvr == q'.cvr && linkedCompatC es rel t t'
termination_by structural a => a
def linkedCompatF (es : Array EnumInfo) (rel : Nat → Nat → Bool) : FunType → FunType → Bool
  | .mk r ps v pr, .mk r' ps' v' pr' =>
    linkedCompatQ es rel r r' &&
    match pr, pr' with
    | true, true => linkedCompatL es rel ps ps' && v == v'
    | true, false => !v && ps.all (linkPromotionInvariant es ·.ty)
    | false, true => !v' && ps'.all (linkPromotionInvariant es ·.ty)
    | false, false => true
termination_by structural f => f
def linkedCompatL (es : Array EnumInfo) (rel : Nat → Nat → Bool) : List QualType → List QualType → Bool
  | [], [] => true
  | .mk t _ _ :: as, .mk t' _ _ :: bs => linkedCompatC es rel t t' && linkedCompatL es rel as bs
  | _, _ => false
termination_by structural l => l
end

mutual
theorem linkedCompatC_refl (es : Array EnumInfo) (rel : Nat → Nat → Bool) :
    ∀ t : CType, linkedCompatC es rel t t = true
  | .void | .int _ | .enum _ | .float _ | .complex _ | .nullptr => by
    simp [linkedCompatC, CType.same_refl]
  | .composite _ => by simp [linkedCompatC]
  | .pointer a => by simp [linkedCompatC, linkedCompatQ_refl es rel a]
  | .array a n => by simp [linkedCompatC, linkedCompatQ_refl es rel a]
  | .function f => by simp [linkedCompatC, linkedCompatF_refl es rel f]
  | .atomic a _ _ => by simp [linkedCompatC, linkedCompatC_refl es rel a]
theorem linkedCompatQ_refl (es : Array EnumInfo) (rel : Nat → Nat → Bool) :
    ∀ a : QualType, linkedCompatQ es rel a a = true
  | .mk t _ _ => by simp [linkedCompatQ, linkedCompatC_refl es rel t]
theorem linkedCompatF_refl (es : Array EnumInfo) (rel : Nat → Nat → Bool) :
    ∀ f : FunType, linkedCompatF es rel f f = true
  | .mk r ps _ pr => by
    cases pr <;> simp [linkedCompatF, linkedCompatQ_refl es rel r, linkedCompatL_refl es rel ps]
theorem linkedCompatL_refl (es : Array EnumInfo) (rel : Nat → Nat → Bool) :
    ∀ l : List QualType, linkedCompatL es rel l l = true
  | [] => by simp [linkedCompatL]
  | .mk t _ _ :: as => by simp [linkedCompatL, linkedCompatC_refl es rel t, linkedCompatL_refl es rel as]
end

/-- The memo of `linkedCompatC`, for the enums `es` and the relation `rel`:
pairs of function types found compatible or not, by the pair of their
addresses (`PairMemo`). -/
abbrev LinkedCompatMemo (es : Array EnumInfo) (rel : Nat → Nat → Bool) := PairMemo (linkedCompatC es rel)

/-- What the walks return: the memo, and the result with its proof. -/
abbrev LinkedCompatRes (es : Array EnumInfo) (rel : Nat → Nat → Bool) (x : Bool) :=
  PairRes (linkedCompatC es rel) x

mutual
/-- `linkedCompatC`, with the pointer-equality shortcut at every type
(`PairMemo.sameOr`, the relation being reflexive), and through the memo
of pairs of function types, so that a pair of nodes met along several
paths (typedefs of function types each taking and returning the one
before) is compared once. (Each a `partial def` whose result carries its
proof.) -/
partial def linkedCompatCM (es : Array EnumInfo) (rel : Nat → Nat → Bool)
    (S : Squash (LinkedCompatMemo es rel)) (a b : CType) :
    LinkedCompatRes es rel (linkedCompatC es rel a b) :=
  PairMemo.sameOr (fun _ => true) (linkedCompatC_refl es rel) S a b fun _ =>
    match ha : a, hb : b with
    | .pointer x, .pointer y =>
      let r := linkedCompatQM es rel S x y
      ⟨r.1, by simp [linkedCompatC, r.2]⟩
    | .array x n, .array y m =>
      let r := linkedCompatQM es rel S x y
      ⟨(r.1.1, r.1.2 && (n == m || !n.isFixedLen || !m.isFixedLen)),
        by simp [linkedCompatC, r.2]⟩
    | .function f, .function g =>
      let r := PairMemo.through S a b fun S =>
        let r := linkedCompatFM es rel S f g
        ⟨r.1, by rw [r.2, ha, hb]; simp [linkedCompatC]⟩
      ⟨r.1, by rw [r.2, ha, hb]⟩
    | .atomic x _ _, .atomic y _ _ =>
      let r := linkedCompatCM es rel S x y
      ⟨r.1, by simp [linkedCompatC, r.2]⟩
    | a, b => ⟨(S, linkedCompatC es rel a b), rfl⟩

partial def linkedCompatQM (es : Array EnumInfo) (rel : Nat → Nat → Bool)
    (S : Squash (LinkedCompatMemo es rel)) (a b : QualType) :
    LinkedCompatRes es rel (linkedCompatQ es rel a b) :=
  match a, b with
  | .mk t q _, .mk t' q' _ =>
    if hq : (q.cvr == q'.cvr) = true then
      let r := linkedCompatCM es rel S t t'
      ⟨r.1, by simp only [linkedCompatQ, r.2, hq, Bool.true_and]⟩
    else ⟨(S, false), by simp only [linkedCompatQ]; simp [hq]⟩

partial def linkedCompatFM (es : Array EnumInfo) (rel : Nat → Nat → Bool)
    (S : Squash (LinkedCompatMemo es rel)) (f g : FunType) :
    LinkedCompatRes es rel (linkedCompatF es rel f g) :=
  match f, g with
  | .mk r ps v pr, .mk r' ps' v' pr' =>
    let rr := linkedCompatQM es rel S r r'
    if hr : rr.1.2 = true then
      match pr, pr' with
      | true, true =>
        let rl := linkedCompatLM es rel rr.1.1 ps ps'
        ⟨(rl.1.1, rl.1.2 && v == v'), by simp [linkedCompatF, ← rr.2, hr, rl.2]⟩
      | true, false =>
        ⟨(rr.1.1, !v && ps.all (linkPromotionInvariant es ·.ty)), by simp [linkedCompatF, ← rr.2, hr]⟩
      | false, true =>
        ⟨(rr.1.1, !v' && ps'.all (linkPromotionInvariant es ·.ty)), by simp [linkedCompatF, ← rr.2, hr]⟩
      | false, false => ⟨(rr.1.1, true), by simp [linkedCompatF, ← rr.2, hr]⟩
    else ⟨(rr.1.1, false), by simp [linkedCompatF, ← rr.2, hr]⟩

partial def linkedCompatLM (es : Array EnumInfo) (rel : Nat → Nat → Bool)
    (S : Squash (LinkedCompatMemo es rel)) (l l' : List QualType) :
    LinkedCompatRes es rel (linkedCompatL es rel l l') :=
  match l, l' with
  | [], [] => ⟨(S, true), by simp [linkedCompatL]⟩
  | .mk t _ _ :: as, .mk t' _ _ :: bs =>
    let r := linkedCompatCM es rel S t t'
    if hr : r.1.2 = true then
      let rs := linkedCompatLM es rel r.1.1 as bs
      ⟨rs.1, by simp [linkedCompatL, ← r.2, hr, rs.2]⟩
    else ⟨(r.1.1, false), by simp [linkedCompatL, ← r.2, hr]⟩
  | [], _ :: _ | _ :: _, [] => ⟨(S, false), by simp [linkedCompatL]⟩
end

/-- The pairs of members of two compatible structures or unions that C11
6.2.7p1 compares: in order, for structures; for unions, the members of the
same names (in any order: each name once in each), and the unnamed members
(anonymous structures and unions, unnamed bit-fields) in their order among
the unnamed ones. None when the members do not correspond so. -/
def linkedMemberPairs (c d : Composite) : Option (Array (Member × Member)) :=
  if c.members.size != d.members.size then none
  else if !c.isUnion then some (c.members.zip d.members)
  else
    let named (x : Composite) := x.members.filter (·.name.isSome)
    let unnamed (x : Composite) := x.members.filter (·.name.isNone)
    if !(named c |>.map (·.name)).toList.Nodup || !(named d |>.map (·.name)).toList.Nodup ||
        (unnamed c).size != (unnamed d).size then none
    else do
      let ps ← (named c).mapM fun m => (d.members.find? (·.name == m.name)).map (m, ·)
      return ps ++ (unnamed c).zip (unnamed d)

/-- Why two complete entries of a linked table are not compatible as
definitions of separate translation units (C11 6.2.7p1), given the
relation `rel` of the composites their members reach and the enums `es`
(`linkedCompatC`, through the memo `S`, which it returns): the same kind
and tag (or both untagged), complete and not local to a function, the same
size and alignment, and pairs of members (`linkedMemberPairs`) of the same
names, offsets, bit-field widths and qualifiers, of compatible types. None
when they are. -/
def linkedPairError? (es : Array EnumInfo) (rel : Nat → Nat → Bool) (S : Squash (LinkedCompatMemo es rel))
    (c d : Composite) : Option String × Squash (LinkedCompatMemo es rel) := Id.run do
  if !c.complete || !d.complete || c.inFunction || d.inFunction then
    return (some "not two complete definitions outside a function", S)
  if c.isUnion != d.isUnion || c.tag != d.tag then return (some "not of the same kind and tag", S)
  if c.size != d.size || c.align != d.align then return (some "not of the same size and alignment", S)
  let some ps := linkedMemberPairs c d | return (some "not of corresponding members", S)
  let mut S := S
  for h : k in [0:ps.size] do
    let (m, n) := ps[k]
    if !(m.name == n.name && m.offset == n.offset && m.bitField.map (·.width) == n.bitField.map (·.width) &&
        m.type.quals.cvr == n.type.quals.cvr) then
      return (some s!"member {k} differs", S)
    let r := linkedCompatCM es rel S m.type.ty n.type.ty
    S := r.1.1
    if !r.1.2 then return (some s!"member {k} is not of a compatible type", S)
  return (none, S)

/-- `linkedTagCompat` of two types: of two composite types. -/
def Program.linkedTagCompatTy (p : Program) : CType → CType → Bool
  | .composite i, .composite j => p.linkedTagCompat i j
  | _, _ => false

end LeanCFrontend.Ast
