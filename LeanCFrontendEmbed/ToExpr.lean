/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import Lean.ToExpr
import Lean.Elab.Deriving.Meta.ToExpr
import LeanCFrontend.Pinned

/-!
# The freeze: `ToExpr` for the elaborated AST

`ToExpr` instances for `LeanCFrontend.Elaborated` and everything in it, and for
a pinned environment's `Record`, derived structurally: the literal that
`include_c` gives is the `toExpr` image of the value, and evaluating the
literal gives back the identical value. The instances use no sharing, so
equal values give equal literals.
-/

open Lean

namespace LeanCFrontend

namespace Embed

/-- The literal of the array `a`, whose elements have the literals `f`: a
balanced tree of `Array.append`s of `List.toArray` literals of at most 32
elements, so that its depth grows with the logarithm of its size (a
single list literal of a program's thousands of declarations is too deep
for the compiler and the kernel). -/
partial def arrayLit {α : Type} (ty : Expr) (f : α → Expr) (a : Array α) : Expr :=
  go 0 a.size
where
  go (lo hi : Nat) : Expr :=
    if hi - lo ≤ 32 then
      let l := (a.extract lo hi).toList.foldr (init := mkApp (mkConst ``List.nil [Level.zero]) ty)
        fun x acc => mkApp3 (mkConst ``List.cons [Level.zero]) ty (f x) acc
      mkApp2 (mkConst ``List.toArray [Level.zero]) ty l
    else
      let mid := (lo + hi) / 2
      mkApp3 (mkConst ``Array.append [Level.zero]) ty (go lo mid) (go mid hi)

/-- Arrays as `arrayLit` gives them, for every array of the AST. -/
scoped instance (priority := high) arrayToExpr {α : Type} [ToExpr α] : ToExpr (Array α) where
  toExpr a := arrayLit (toTypeExpr α) toExpr a
  toTypeExpr := mkApp (mkConst ``Array [Level.zero]) (toTypeExpr α)

end Embed

open Embed

deriving instance ToExpr for IntKind
deriving instance ToExpr for FloatKind
deriving instance ToExpr for SrcPos
deriving instance ToExpr for SrcRange
deriving instance ToExpr for Severity
deriving instance ToExpr for DiagNote
deriving instance ToExpr for MacroExpansion
deriving instance ToExpr for Diagnostic
deriving instance ToExpr for AsmReg
deriving instance ToExpr for AsmPlace
deriving instance ToExpr for AsmConstraint
deriving instance ToExpr for AsmOutputMode

namespace Ast
deriving instance ToExpr for FloatBits
deriving instance ToExpr for Quals
deriving instance ToExpr for ArrayLen
deriving instance ToExpr for CType, QualType, FunType
deriving instance ToExpr for BitFieldLayout
deriving instance ToExpr for Member
deriving instance ToExpr for Composite
deriving instance ToExpr for EnumInfo
deriving instance ToExpr for ValueCat
deriving instance ToExpr for ConvKind
deriving instance ToExpr for ArithKind
deriving instance ToExpr for CmpKind
deriving instance ToExpr for ArithOp
deriving instance ToExpr for CmpOp
deriving instance ToExpr for UnaryArith
deriving instance ToExpr for VarRef
deriving instance ToExpr for LocalVar
deriving instance ToExpr for SubobjectStep
deriving instance ToExpr for OverflowOp
deriving instance ToExpr for Builtin
deriving instance ToExpr for BuiltinQuals
deriving instance ToExpr for BuiltinType
deriving instance ToExpr for BuiltinParam
deriving instance ToExpr for BuiltinResult
deriving instance ToExpr for BuiltinDecl
deriving instance ToExpr for MemOrder
deriving instance ToExpr for AtomicRMWOp
deriving instance ToExpr for AsmOutput
deriving instance ToExpr for AsmInput
deriving instance ToExpr for AsmInfo
deriving instance ToExpr for Pragma.EmitKind
deriving instance ToExpr for Pragma
deriving instance ToExpr for ForInit
deriving instance ToExpr for Expr, ExprNode, InitStep, Stmt
deriving instance ToExpr for Linkage
deriving instance ToExpr for StorageDuration
deriving instance ToExpr for DefStatus
deriving instance ToExpr for DeclScope
deriving instance ToExpr for DeclStorage
deriving instance ToExpr for Spelling
deriving instance ToExpr for DeclLoc
deriving instance ToExpr for FunctionDef
deriving instance ToExpr for Visibility
deriving instance ToExpr for TlsModel
deriving instance ToExpr for SymbolAttrs
deriving instance ToExpr for StaticInit
deriving instance ToExpr for DataItem
deriving instance ToExpr for GlobalInit
deriving instance ToExpr for GlobalVar
deriving instance ToExpr for OuterBound
deriving instance ToExpr for Param
deriving instance ToExpr for FunctionBody
deriving instance ToExpr for FunctionDecl
deriving instance ToExpr for StringData
deriving instance ToExpr for FileAsm
deriving instance ToExpr for Program
end Ast

deriving instance ToExpr for Elaborated

deriving instance ToExpr for InternalCpp.FileQuery

namespace Pinned
deriving instance ToExpr for Event
deriving instance ToExpr for Record
end Pinned

end LeanCFrontend
