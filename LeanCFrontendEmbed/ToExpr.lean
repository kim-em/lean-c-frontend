/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import Lean.ToExpr
import Lean.Elab.Deriving.Meta.ToExpr
import LeanCFrontend.Pinned
import LeanCFrontendEmbed.Freeze

/-!
# The freeze of the elaborated AST

`Freeze` instances (`LeanCFrontendEmbed/Freeze.lean`) for `LeanCFrontend.Elaborated`
and everything in it: derived `ToExpr` for the types without types inside,
and `derive_freeze` for the others, so that the types are written once
each, as the `let`s of the literal. A pinned environment's `Record` has
`ToExpr`. Equal values give equal literals.
-/

open Lean

namespace LeanCFrontend

namespace Embed

/-- Arrays as `arrayLit` gives them, for every array with `ToExpr`
elements (the record's events). -/
scoped instance (priority := high) arrayToExpr {α : Type} [ToExpr α] : ToExpr (Array α) where
  toExpr a := arrayLit (toTypeExpr α) (a.map toExpr)
  toTypeExpr := mkApp (mkConst ``Array [Level.zero]) (toTypeExpr α)

end Embed

open Embed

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
derive_freeze BitFieldLayout
derive_freeze Member
derive_freeze Composite
derive_freeze EnumInfo
derive_freeze ValueCat
derive_freeze ConvKind
derive_freeze ArithKind
derive_freeze CmpKind
derive_freeze ArithOp
derive_freeze CmpOp
derive_freeze UnaryArith
derive_freeze VarRef
derive_freeze LocalVar
derive_freeze SubobjectStep
derive_freeze OverflowOp
derive_freeze MinMaxOp
derive_freeze IntegralOp
derive_freeze Builtin
derive_freeze BuiltinQuals
derive_freeze BuiltinType
derive_freeze BuiltinParam
derive_freeze BuiltinResult
derive_freeze BuiltinDecl
derive_freeze MemOrder
derive_freeze AtomicRMWOp
derive_freeze AsmOutput
derive_freeze AsmInput
derive_freeze AsmInfo
derive_freeze Pragma.EmitKind
derive_freeze Pragma
derive_freeze ForInit
derive_freeze Expr ExprNode InitStep Stmt
derive_freeze Linkage
derive_freeze StorageDuration
derive_freeze DefStatus
derive_freeze DeclScope
derive_freeze DeclStorage
derive_freeze Spelling
derive_freeze SysOrigin
derive_freeze DeclProvenance
derive_freeze DeclLoc
derive_freeze FunctionDef
derive_freeze Visibility
derive_freeze TlsModel
derive_freeze SymbolAttrs
derive_freeze StaticInit
derive_freeze DataItem
derive_freeze GlobalInit
derive_freeze GlobalVar
derive_freeze OuterBound
derive_freeze Param
derive_freeze FunctionBody
derive_freeze FunctionDecl
derive_freeze StringData
derive_freeze FileAsm
derive_freeze Program
end Ast

derive_freeze Elaborated

deriving instance ToExpr for InternalCpp.FileQuery

namespace Pinned
deriving instance ToExpr for Event
deriving instance ToExpr for Record
end Pinned

end LeanCFrontend
