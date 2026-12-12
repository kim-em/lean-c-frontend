/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Target
import LeanCFrontend.Dialect

/-!
# Options
-/

namespace LeanCFrontend

/-- Which preprocessor to use. -/
inductive CppMode where
  /-- The host `cc -E`, invoked as documented in `docs/PREPROCESSING.md`. -/
  | external
  /-- The built-in preprocessor (milestone 11). -/
  | internal
  deriving DecidableEq, Repr, Inhabited, BEq

/-- A `-D` or `-U` option. They are applied in command-line order. -/
inductive MacroOption where
  /-- `-Dname` or `-Dname=body`; the string is the option's argument. -/
  | define (arg : String)
  /-- `-Uname`. -/
  | undef (name : String)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Options that determine the meaning of a translation unit. -/
structure Options where
  target : Target := Target.x86_64_linux
  dialect : Dialect := Dialect.default
  cpp : CppMode := .external
  /-- The host C compiler used for `--cpp=external`. -/
  hostCC : String := "cc"
  includeDirs : Array String := #[]
  macros : Array MacroOption := #[]
  /-- `-include` files, in order. -/
  preIncludes : Array String := #[]
  /-- `-fpermissive`. -/
  permissive : Bool := false
  /-- `-w`: suppress warnings. -/
  noWarnings : Bool := false

instance : Inhabited Options := ⟨{}⟩

end LeanCFrontend
