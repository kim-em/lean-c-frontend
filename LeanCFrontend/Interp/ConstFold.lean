/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Interp.Run
import LeanCFrontend.Elab.ConstEval

/-!
# The constant-folding property test

PLAN.md, *Proofs*: for a well-typed integer constant expression whose
evaluation is defined, `constEval e = some v` implies that the interpreter
evaluates `e` to `v` in any environment and memory state. Until that
theorem is proved, this module checks it as a property on a program: every
integer-typed subexpression of every function body that the elaborator's
`evalIntConst` folds (without division by zero or overflow) is also
evaluated by the interpreter, in a state with no objects, and the two
values must agree. An interpreter result of undefined behaviour means the
evaluation is not defined; such expressions are counted separately.
-/

namespace LeanCFrontend.Interp

open Ast

structure FoldReport where
  checked : Nat := 0
  undefined : Nat := 0
  mismatches : Array String := #[]

/-- Check the property on every function body of `p`. -/
def checkConstFold (opts : Options) (p : Program) : FoldReport := Id.run do
  let st : Elab.State :=
    { target := opts.target, dialect := opts.dialect, opts, composites := p.composites, enums := p.enums }
  let ctx := mkCtx p opts.target
  let cfg : Config := {}
  let mut r : FoldReport := {}
  for fd in p.functions do
    let some b := fd.body | continue
    for e in exprsOfStmt b.body #[] do
      if e.node matches .intConst _ then continue
      if (intKindOf? p e.ty.ty).isNone then continue
      match (Elab.evalIntConst st e).run false with
      | .ok (v, false) =>
        let s0 : IState := { ctx, cfg, fuel := cfg.fuel }
        match (evalRV e).run s0 with
        | .ok (.int w) _ =>
          if w == v then r := { r with checked := r.checked + 1 }
          else r := { r with mismatches := r.mismatches.push s!"{e.loc}: folded to {v}, evaluated to {w}" }
        | .error (.ub ..) _ => r := { r with undefined := r.undefined + 1 }
        | .ok other _ =>
          r := { r with mismatches := r.mismatches.push s!"{e.loc}: folded to {v}, evaluated to {repr other}" }
        | .error other _ =>
          r := { r with mismatches := r.mismatches.push s!"{e.loc}: folded to {v}, evaluation stopped: {repr other}" }
      | _ => pure ()
  return r

end LeanCFrontend.Interp
