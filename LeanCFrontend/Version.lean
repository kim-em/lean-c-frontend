/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/

/-!
# Version and feature set
-/

namespace LeanCFrontend

/-- The frontend version, as `(major, minor, patch)`. -/
def version : Nat × Nat × Nat := (0, 1, 0)

def versionString : String :=
  let (a, b, c) := version
  s!"{a}.{b}.{c}"

/-- The frontend's capabilities: names for options and behaviours a
consumer may test for before relying on them (`lean-cfront --capabilities`
prints them, one per line; docs/INTERFACE.md, *Frontend capabilities*).
They are not the AST document's `"capabilities"` (`Ast.JsonCodec.capabilities`),
which are guarantees of each encoded program. `"empty-ident-list-as-void"`:
the option `--empty-params-as-void` (`Options.emptyParamsAsVoid`, #430),
which since #460 only refuses the calls with arguments of a function
defined with `()`, and no longer gives the definition a prototype.
`"warning-options"`: GCC's `-Werror=NAME`, `-Wno-error=NAME`, `-WNAME` and
`-Wno-NAME` (`Options.warnings`, #473), for the names `--warning-names`
lists. -/
def frontendCapabilities : Array String := #["empty-ident-list-as-void", "warning-options"]

/-- Optional language features that this build of the frontend implements.
Each one controls a `__STDC_NO_*__` macro. -/
structure Features where
  /-- Variable-length arrays and variably modified types (milestone 10). -/
  vla : Bool
  /-- `_Atomic` and `<stdatomic.h>` (milestone 9). -/
  atomics : Bool
  /-- `_Thread_local` and `<threads.h>` (milestone 9). -/
  threads : Bool
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The features implemented so far. -/
def Features.current : Features := { vla := true, atomics := true, threads := true }

end LeanCFrontend
