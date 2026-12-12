/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Syntax.Parser
import LeanCFrontend.Syntax.Print

/-!
# The parser-level round trip

`print` then `parse` gives back an equal syntax tree (locations aside),
and printing is idempotent.
-/

namespace LeanCFrontend.Syntax

/-- Check the round trip on a parsed tree. Returns `none` on success, or a
description of the first difference. -/
def checkRoundTrip (d : Dialect) (tu : TranslationUnit) : Option String :=
  let text1 := Print.translationUnit tu (guardGnu := !d.gnu)
  let (tu2, ds) := parseText d "<round-trip>" text1
  if !ds.isEmpty then
    some s!"the printed tree does not re-parse: {ds[0]!.render}"
  else if tu2.decls.size != tu.decls.size then
    some s!"re-parsing gives {tu2.decls.size} external declarations, not {tu.decls.size}"
  else
    match (List.range tu.decls.size).find? (fun i => !(tu.decls[i]! == tu2.decls[i]!)) with
    | some i =>
      some s!"external declaration {i} differs after the round trip:\n  {Print.externalDecl tu.decls[i]!}\n  {Print.externalDecl tu2.decls[i]!}"
    | none =>
      let text2 := Print.translationUnit tu2 (guardGnu := !d.gnu)
      if text1 != text2 then some "printing is not idempotent" else none

end LeanCFrontend.Syntax
