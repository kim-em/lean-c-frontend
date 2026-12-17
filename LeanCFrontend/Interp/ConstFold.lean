/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Interp.Run
import LeanCFrontend.Elab.Decl

/-!
# The constant-folding property test

PLAN.md, *Proofs*: for a well-typed integer constant expression whose
evaluation is defined, `constEval e = some v` implies that the interpreter
evaluates `e` to `v` in any environment and memory state. That theorem is
proved (`ConstFoldProof.lean`, `constFold`); this module checks it as a
property on a program, for

- every integer constant expression the elaborator folded where the
  language requires one (array sizes, enumerator values, case labels,
  bit-field widths, alignments, designators, static assertions:
  `Elab.State.folds`), and
- every integer-typed subexpression of every function body that
  `Elab.evalIntConst` folds, with the program's named constants.

Each is evaluated by the interpreter after the program's static objects
are laid out, and the values must agree. The elaborator folds only
expressions without overflow, division by zero or other undefined
behaviour (`foldIntArith` flags a left shift of a negative value, and
`INT_MIN % -1`, as an overflow), so an interpreter result of undefined behaviour is a mismatch
too. Expressions that name automatic `constexpr` objects need a frame and
are skipped.
-/

namespace LeanCFrontend.Interp

open Ast

structure FoldReport where
  checked : Nat := 0
  /-- How many of the checked expressions are folding sites. -/
  sites : Nat := 0
  skipped : Nat := 0
  mismatches : Array String := #[]

/-- Whether `e` names an automatic object. -/
def namesLocal (e : Expr) : Bool :=
  (exprsOfExpr e #[]).any fun x => x.node matches .var (.local _) | .compoundLit ..

/-- Check the property on `p`, with what its elaboration recorded. -/
def checkConstFold (opts : Options) (p : Program) (rec : Elab.FoldRecord) : FoldReport := Id.run do
  let st : Elab.State :=
    { target := opts.target, dialect := opts.dialect, opts, composites := p.composites,
      enums := p.enums, constants := rec.constants }
  let ctx := mkCtx p opts.target
  let cfg : Config := {}
  let s0 : IState := { ctx, cfg, fuel := cfg.fuel }
  let mut r : FoldReport := {}
  let s1 ← match (setup : M Unit).run s0 with
    | .ok _ s => pure s
    | .error e _ =>
      return { r with mismatches := #[s!"the program's static objects cannot be laid out: {repr e}"] }
  let check (r : FoldReport) (e : Expr) (v : Int) : FoldReport :=
    match (evalRV e).run s1 with
    | .ok (.int w) _ =>
      if w == v then { r with checked := r.checked + 1 }
      else { r with mismatches := r.mismatches.push s!"{e.loc}: folded to {v}, evaluated to {w}" }
    | .ok other _ =>
      { r with mismatches := r.mismatches.push s!"{e.loc}: folded to {v}, evaluated to {repr other}" }
    | .error other _ =>
      { r with mismatches := r.mismatches.push s!"{e.loc}: folded to {v}, evaluation stopped: {repr other}" }
  for (e, v) in rec.folds do
    if namesLocal e then r := { r with skipped := r.skipped + 1 }
    else
      let before := r.checked
      r := check r e v
      if r.checked > before then r := { r with sites := r.sites + 1 }
  for fd in p.functions do
    let some b := fd.body | continue
    for e in exprsOfStmt b.body #[] do
      if e.node matches .intConst _ then continue
      if (intKindOf? p e.ty.ty).isNone then continue
      if namesLocal e then continue
      match (Elab.evalIntConst st e).run false with
      | .ok (v, false) => r := check r e v
      | _ => pure ()
  return r

end LeanCFrontend.Interp
