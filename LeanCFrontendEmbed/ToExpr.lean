/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import Lean.ToExpr
import Lean.Elab.Deriving.ToExpr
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

namespace Pinned
deriving instance ToExpr for Event
deriving instance ToExpr for Record
end Pinned

end LeanCFrontend
