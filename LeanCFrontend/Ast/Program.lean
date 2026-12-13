/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Ast.Expr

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
  attrs : SymbolAttrs := {}
  loc : SrcPos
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
  /-- The alignment of the function's code requested with
  `__attribute__((aligned(N)))`, in bytes (the largest, over its
  declarations), if any. -/
  align : Option Nat := none
  loc : SrcPos
  deriving Repr, Inhabited, BEq

/-- An anonymous read-only array object holding a string literal. -/
structure StringData where
  symbol : String
  /-- The element type: `char`, `unsigned char` (C23 `u8`), or the types of
  `char16_t`, `char32_t` and `wchar_t`. -/
  elem : IntKind
  /-- The code units, including the terminating null. -/
  units : Array Nat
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
  deriving Repr, Inhabited, BEq

end LeanCFrontend.Ast
