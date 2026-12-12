/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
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
def Features.current : Features := { vla := false, atomics := false, threads := false }

end LeanCFrontend
