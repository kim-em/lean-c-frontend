/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Ast.Program

/-!
# The floating-point operations of `#pragma STDC FENV_ACCESS ON`

The nodes that are floating-point operations, which carry the `fenvAccess`
flag in the pragma's scope (`docs/AST.md`, *The floating-point
environment*): the arithmetic, comparison, compound assignment and
increment nodes of a floating kind, the value conversions to or from a
floating type, `__builtin_sqrt` and the elementwise minimum and maximum
(`Builtin.floatingOp`).
-/

namespace LeanCFrontend.Ast.Fenv

/-- A floating type: real floating or complex. -/
def floatingTy : CType → Bool
  | .float _ | .complex _ => true
  | _ => false

def floatingArith : ArithKind → Bool
  | .float | .double | .longDouble | .complexFloat | .complexDouble => true
  | _ => false

def floatingCmp : CmpKind → Bool
  | .float | .double | .longDouble | .complexFloat | .complexDouble => true
  | _ => false

/-- Whether a conversion of `kind` from `src` to `dst` is a floating-point
operation: a value conversion between different types at least one of
which is floating (it may round, or raise an exception, even widening:
`float` to `double` raises invalid for a signalling NaN), or the
conversion of a floating value to `_Bool` (a comparison with zero). A
floating constant converted to an integer type is not one: like an
integer constant expression it is converted at translation time (C11
6.6p6, F.8.4). -/
def floatingConv (kind : ConvKind) (x : Expr) (dst : CType) : Bool :=
  let src := x.ty.ty
  let valueConv := match kind with
    | .usualArith | .defaultArgPromotion | .assign | .cast | .toBool => true
    | _ => false
  let constToInt := match x.node, dst with
    | .floatConst _, .int _ | .floatConst _, .enum _ => true
    | _, _ => false
  valueConv && (floatingTy src || floatingTy dst) && !src.same dst && !constToInt

end LeanCFrontend.Ast.Fenv
