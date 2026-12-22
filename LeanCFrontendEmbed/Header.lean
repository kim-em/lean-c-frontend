/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import Lean.Elab.Command
import LeanCFrontendEmbed.IncludeC
import LeanCFrontend.Check.Header

/-!
# Header programs and the units on them (issue #409)

`c_header hdr := include_c "hdr.c" using "m.json"` freezes the header
program (a primary file that only includes the header) as the constant
`hdr : Embed.Included`, as `include_c` does, and its summary as
`hdr.summary : Check.HeaderSummary` (`Check.HeaderSummary.of`, the sets of
its symbols and names as search trees), and records the program for the
units on it: `include_c "f.c" using "m.json" extending hdr` freezes a unit
whose program is `hdr`'s extended by the unit's own declarations as
`TailIncluded.toIncluded hdr.elaborated.program tail`, whose program is
`hdr.elaborated.program.extend tail` (`Ast.Program.extend`), with only the
tail in its literal. The tail is found by compiled code at elaboration
time (`Check.tailOf?`) and the result checked against the elaborated
unit (`Pinned.sameProgram`); a unit that does not extend the header
program (it adds or completes a struct, union or enum, defines or
redeclares what the header declares, or adds a thread-local or undefined
weak symbol) is frozen whole, as by `include_c`,
with a warning that says why. See `docs/INTERFACE.md`, *Units on a header
program*.
-/

namespace LeanCFrontend.Embed

open Lean Elab Term Command

derive_freeze Ast.Tail

/-- The literal of a search tree (of names, or of a symbol table). -/
partial def freezeHTree {β : Type} [Freeze β] : HTree β → FreezeM Lean.Expr
  | .nil => pure (mkApp (mkConst ``HTree.nil) (Freeze.type β))
  | .node h b lo hi => do
    let pair := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``String) (Freeze.type β)
    let entry (k : String) (v : β) : FreezeM Lean.Expr := do
      return mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkConst ``String) (Freeze.type β) (toExpr k)
        (← freeze v)
    let es ← b.mapM fun (k, v) => entry k v
    return mkApp5 (mkConst ``HTree.node) (Freeze.type β) (toExpr h) (listLit pair es)
      (← freezeHTree lo) (← freezeHTree hi)

instance {β : Type} [Freeze β] : Freeze (HTree β) where
  freeze := freezeHTree
  type := mkApp (mkConst ``HTree) (Freeze.type β)

derive_freeze Check.GlobalSym
derive_freeze Check.FunctionSym
derive_freeze Check.StringSym
derive_freeze Check.Sym
derive_freeze Check.HeaderSummary

/-- A unit on a header program, but for the header program: its tail, and
the rest of what `include_c` gives. -/
structure TailIncluded where
  tail : Ast.Tail
  diagnostics : Array Diagnostic
  record : Pinned.Record
  manifestPath : String
  manifest : Pinned.Manifest
  source : ByteArray

open ManifestFreeze in
derive_freeze TailIncluded

/-- The unit of the tail `x` on the header program `H`: its program is
`H.extend x.tail`. -/
def TailIncluded.toIncluded (H : Ast.Program) (x : TailIncluded) : Included where
  elaborated := { program := H.extend x.tail, diagnostics := x.diagnostics }
  record := x.record
  manifestPath := x.manifestPath
  manifest := x.manifest
  source := x.source

/-- The header programs declared by `c_header`, by the name of their
constant. -/
initialize headerExt : SimplePersistentEnvExtension (Name × Ast.Program) (NameMap Ast.Program) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, p) => m.insert n p
    addImportedFn := mkStateFromImportedEntries (fun m (n, p) => m.insert n p) {} }

/-- Add the noncomputable definition `n : type := value`, without
elaborating the value again. -/
def addFrozen (n : Name) (type value : Lean.Expr) : CoreM Unit := do
  let hints := ReducibilityHints.regular (getMaxHeight (← getEnv) value + 1)
  let d : DefinitionVal := { name := n, levelParams := [], type, value, hints, safety := .safe }
  addDecl (.defnDecl d)
  modifyEnv (addNoncomputable · n)

/-- `c_header hdr := include_c "hdr.c" using "m.json"`: the header program
`hdr` and its summary `hdr.summary`, for the units on it (`include_c …
extending hdr`). -/
syntax (name := cHeader) "c_header " ident " := " "include_c " str " using " str : command

@[command_elab cHeader] def elabCHeader : CommandElab := fun stx => do
  let id : Ident := ⟨stx[1]⟩
  let some rel := stx[4].isStrLit? | throwUnsupportedSyntax
  let some man := stx[6].isStrLit? | throwUnsupportedSyntax
  let declName := (← getCurrNamespace) ++ id.getId
  let v ← match ← includeIO (← getFileName) man rel with
    | .ok v => pure v
    | .error e => throwError "c_header: {e}"
  let p := v.elaborated.program
  liftCoreM do
    addFrozen declName (mkConst ``Included) (freezeLit v)
    addFrozen (declName ++ `summary) (mkConst ``Check.HeaderSummary) (freezeLit (Check.HeaderSummary.of p))
  modifyEnv (headerExt.addEntry · (declName, p))
  addDeclarationRangesFromSyntax declName stx id

/-- `include_c "f.c" using "m.json" extending hdr`: `include_c`, for a unit
on the header program `hdr` (`c_header`), frozen as `hdr`'s program
extended by its tail. -/
syntax (name := includeCExtending) "include_c " str " using " str " extending " ident : term

@[term_elab includeCExtending] def elabIncludeCExtending : TermElab := fun stx _ => do
  let some rel := stx[1].isStrLit? | throwUnsupportedSyntax
  let some man := stx[3].isStrLit? | throwUnsupportedSyntax
  let hdr ← realizeGlobalConstNoOverloadWithInfo stx[5]
  let some H := (headerExt.getState (← getEnv)).find? hdr
    | throwError "include_c: '{hdr}' is not a header program (declare it with `c_header`)"
  let v ← match ← includeIO (← getFileName) man rel with
    | .ok v => pure v
    | .error e => throwError "include_c: {e}"
  let u := v.elaborated.program
  match Check.tailOf? H u with
  | .ok tail =>
    unless Pinned.sameProgram (H.extend tail) u do
      throwError "include_c: internal error: the unit is not the header program '{hdr}' extended by its tail"
    let x : TailIncluded := { tail, diagnostics := v.elaborated.diagnostics, record := v.record,
                              manifestPath := v.manifestPath, manifest := v.manifest, source := v.source }
    let hExpr := mkApp (mkConst ``Elaborated.program) (mkApp (mkConst ``Included.elaborated) (mkConst hdr))
    return mkApp2 (mkConst ``TailIncluded.toIncluded) hExpr (freezeLit x)
  | .error why =>
    logWarning m!"include_c: the unit does not extend the header program '{hdr}': {why}. It is frozen whole, \
      as by `include_c` without `extending`, and its proofs cannot share the header's (Check.wellTyped_extend)"
    return freezeLit v

end LeanCFrontend.Embed
