/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Ast.Types

/-!
# Erasing enumerated types: types (issue #374)

`CType.eraseEnums es ty`: `ty` with each complete enumerated type of the
enum table `es` replaced by its compatible integer type, at any depth. See
`LeanCFrontend.Ast.EraseEnums.Defs`; the erasure of a program erases its
types through a memo (`LeanCFrontend.Ast.EraseEnums`).
-/

namespace LeanCFrontend.Ast

/-- The compatible integer type of enumerated type `id` of the enum table
`es`, if that type is complete. -/
def enumCompat? (es : Array EnumInfo) (id : EnumId) : Option IntKind :=
  match es[id]? with
  | some e => if e.complete then some e.compatible else none
  | none => none

mutual
/-- `ty` with each complete enumerated type replaced by its compatible
integer type (`enumCompat?`), at any depth. -/
def CType.eraseEnums (es : Array EnumInfo) : CType → CType
  | .enum id =>
    match enumCompat? es id with
    | some k => .int k
    | none => .enum id
  | .pointer q => .pointer (QualType.eraseEnums es q)
  | .array q n => .array (QualType.eraseEnums es q) n
  | .function f => .function (FunType.eraseEnums es f)
  | .atomic b sz al => .atomic (CType.eraseEnums es b) sz al
  | .void => .void
  | .int k => .int k
  | .float k => .float k
  | .complex k => .complex k
  | .composite id => .composite id
  | .nullptr => .nullptr
def QualType.eraseEnums (es : Array EnumInfo) : QualType → QualType
  | .mk t q w => .mk (CType.eraseEnums es t) q w
def FunType.eraseEnums (es : Array EnumInfo) : FunType → FunType
  | .mk r ps v p => .mk (QualType.eraseEnums es r) (QualType.eraseEnumsList es ps) v p
def QualType.eraseEnumsList (es : Array EnumInfo) : List QualType → List QualType
  | [] => []
  | q :: qs => QualType.eraseEnums es q :: QualType.eraseEnumsList es qs
end

end LeanCFrontend.Ast
