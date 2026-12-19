/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/

/-!
# `-D` and `-U` options

On their own, with no imports, so that `LeanCFrontend.Pinned.Types` can
name them without the rest of `LeanCFrontend.Options` (#355).
-/

namespace LeanCFrontend

/-- A `-D` or `-U` option. They are applied in command-line order. -/
inductive MacroOption where
  /-- `-Dname` or `-Dname=body`; the string is the option's argument. -/
  | define (arg : String)
  /-- `-Uname`. -/
  | undef (name : String)
  deriving DecidableEq, Repr, Inhabited, BEq

end LeanCFrontend
