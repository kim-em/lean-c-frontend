/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import Lean.Elab.Term
import Lean.Util.Path
import LeanCFrontendEmbed.ToExpr

/-!
# `include_c`

`include_c "f.c" using "m.json"` elaborates the primary file `f.c` (a path
in the manifest's source root) in the pinned environment of the manifest
`m.json` (a path relative to the directory of the Lean file), against its
expected record, and gives the result as a literal of type
`LeanCFrontend.Embed.Included`: the freeze of the elaborated program and of
the environment's record (`freezeLit`: a `let` for each distinct type,
around the value). Consumers compile and prove that literal;
they never re-elaborate. See `docs/INTERFACE.md`, *Embedding C in Lean*.
-/

namespace LeanCFrontend.Embed

open Lean Elab Term

/-- What `include_c` gives: the checked program, with its warnings, and
the record of the pinned environment it was elaborated in. -/
structure Included where
  elaborated : Elaborated
  record : Pinned.Record

derive_freeze Included

/-- The toolchain's sysroot, for the toolchain roots: that of the running
Lean, the directory above the one of its executable (`bin/lean`), not
the `lean` on the `PATH` or `LEAN_SYSROOT`, which may be another
toolchain's. Only in the elaborator, whose executable is Lean. -/
def sysroot : IO String := do
  let app ← IO.appPath
  match app.parent.bind (·.parent) with
  | some d => return d.toString
  | none => throw (IO.userError s!"the Lean executable '{app}' is not in a toolchain's bin directory")

/-- Elaborate the primary file `rel` with the manifest at `manifest`
against its expected record: the value, or the error text. -/
def includeIO (manifest rel : String) : IO (Except String Included) := do
  let l ← match ← Pinned.load manifest (some (← sysroot)) with
    | .ok l => pure l
    | .error e => return .error e
  let expected ← match ← Pinned.readExpected l rel with
    | .ok r => pure r
    | .error e => return .error e
  match ← Pinned.checked l rel expected with
  | .ok (e, r) => return .ok { elaborated := e, record := r.record }
  | .error ds => return .error ("\n".intercalate (ds.toList.map (·.render)))

/-- `include_c "f.c" using "m.json"`. -/
syntax (name := includeC) "include_c " str " using " str : term

@[term_elab includeC] def elabIncludeC : TermElab := fun stx _ => do
  let some rel := stx[1].isStrLit? | throwUnsupportedSyntax
  let some man := stx[3].isStrLit? | throwUnsupportedSyntax
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let manifest := (dir / man).toString
  match ← includeIO manifest rel with
  | .ok v => return freezeLit v
  | .error e => throwError "include_c: {e}"

end LeanCFrontend.Embed
