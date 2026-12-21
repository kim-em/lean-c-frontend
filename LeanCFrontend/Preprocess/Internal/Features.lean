/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Dialect
import LeanCFrontend.Preprocess.Headers

/-!
# Feature queries

The built-in preprocessor answers `__has_attribute`, `__has_c_attribute`,
`__has_builtin`, `__has_feature` and `__has_extension` from what this
frontend supports, not from what a host compiler supports (the external
preprocessor's answers describe the host; see `docs/PREPROCESSING.md`).

* `__has_attribute(a)`: 1 for the GNU attributes that the elaborator
  honours (`processAttr` in `LeanCFrontend/Elab/Types.lean`), with or
  without the `__a__` spelling; 0 for attributes that it ignores with a
  warning or rejects.
* `__has_c_attribute(a)`: `202311` (the value C23 gives every standard
  attribute) for the standard attributes, which the elaborator accepts
  without a warning; for `gnu::a` (or `__gnu__::a`), the answer of
  `__has_attribute(a)`.
* `__has_builtin(b)`, `__has_feature(f)` and `__has_extension(f)`: the
  answers that the external preprocessor gives too, from the frontend's
  `__lean_cfront_features.h` (`Headers.features`; docs/PREPROCESSING.md,
  *Feature queries*): `__has_builtin` is 1 exactly for
  `Headers.acceptedBuiltinsFor` the target (without the libc builtins under
  `--reject=libc-builtin`, nor the alloca builtins under `--reject=alloca`), `__has_extension` is 1 for `c_atomic` alone
  (and for nothing under `--reject=atomics`), and `__has_feature` is 0, as
  the frontend claims no feature through it. As there, the operand is not
  macro-replaced.

Clang's `__building_module(X)` is not a query here: both preprocessors
define it as the function-like macro `__building_module(X) 0` (#213;
`runCore` in `Preprocess/Internal.lean`, and `Headers.features`).
-/

namespace LeanCFrontend.InternalCpp

/-- The GNU attributes that the elaborator honours. -/
def supportedGnuAttributes : List String :=
  ["aligned", "packed", "noreturn", "section", "alias", "weak", "visibility", "used", "unused",
   "mode", "always_inline", "noinline", "gnu_inline", "tls_model", "transparent_union",
   "may_alias"]

/-- The standard attributes (C23 6.7.12), accepted without a warning. -/
def standardAttributes : List String :=
  ["deprecated", "fallthrough", "maybe_unused", "nodiscard", "noreturn", "_Noreturn",
   "unsequenced", "reproducible"]

/-- The builtins for which `__has_builtin` is 1 for target `t`: those of the
external preprocessor's features header. -/
def supportedBuiltins (t : Target) (noLibc : Bool := false) (elementwise : Bool := false)
    (noAlloca : Bool := false) : List String :=
  Headers.acceptedBuiltinsFor t noLibc elementwise noAlloca

/-- `__a__` is the same attribute as `a`. -/
def normaliseAttribute (n : String) : String :=
  if n.length > 4 && n.startsWith "__" && n.endsWith "__" then
    String.ofList ((n.toList.drop 2).take (n.length - 4))
  else n

def hasAttribute (name : String) : Nat :=
  if supportedGnuAttributes.contains (normaliseAttribute name) then 1 else 0

/-- `name` is the attribute as written, with `::` for a scoped one. -/
def hasCAttribute (name : String) : Nat :=
  match name.splitOn "::" with
  | [a] => if standardAttributes.contains a || standardAttributes.contains (normaliseAttribute a)
      then 202311 else 0
  | [ns, a] => if ns == "gnu" || ns == "__gnu__" then hasAttribute a else 0
  | _ => 0

def hasBuiltin (t : Target) (name : String) (noLibc : Bool := false) (elementwise : Bool := false)
    (noAlloca : Bool := false) : Nat :=
  if (supportedBuiltins t noLibc elementwise noAlloca).contains name then 1 else 0

/-- `__has_feature`: 0, as with the external preprocessor (the frontend
claims no feature through it). -/
def hasFeature (_name : String) : Nat := 0

/-- `__has_extension`: 1 for `c_atomic` (`_Atomic` and the `__c11_atomic`
builtins, milestone 9) unless the profile rejects atomics (`noAtomics`,
`--reject=atomics`), and 0 for any other name, as with the external
preprocessor's features header. -/
def hasExtension (name : String) (noAtomics : Bool := false) : Nat :=
  if name == "c_atomic" && !noAtomics then 1 else 0

end LeanCFrontend.InternalCpp
