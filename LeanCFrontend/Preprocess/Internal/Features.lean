/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Dialect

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
* `__has_builtin(b)`: 1 for the builtins that the parser or the elaborator
  implements.
* `__has_feature(f)` and `__has_extension(f)`: 1 for the C11 language
  features that are implemented.
-/

namespace LeanCFrontend.InternalCpp

/-- The GNU attributes that the elaborator honours. -/
def supportedGnuAttributes : List String :=
  ["aligned", "packed", "noreturn", "section", "alias", "weak", "visibility", "used", "unused",
   "mode", "always_inline", "noinline", "gnu_inline", "tls_model"]

/-- The standard attributes (C23 6.7.12), accepted without a warning. -/
def standardAttributes : List String :=
  ["deprecated", "fallthrough", "maybe_unused", "nodiscard", "noreturn", "_Noreturn",
   "unsequenced", "reproducible"]

/-- The builtins that the parser (as keywords) or the elaborator
(`LeanCFrontend/Elab/Body.lean`) implements. -/
def supportedBuiltins : List String :=
  ["__builtin_va_arg", "__builtin_offsetof", "__builtin_va_list", "__builtin_types_compatible_p",
   "__builtin_va_start", "__builtin_va_end", "__builtin_va_copy", "__builtin_expect",
   "__builtin_constant_p", "__builtin_huge_val", "__builtin_huge_valf", "__builtin_inf",
   "__builtin_inff", "__builtin_nan", "__builtin_nanf", "__builtin_unreachable",
   "__builtin_trap", "__builtin_bswap16", "__builtin_bswap32", "__builtin_bswap64",
   "__builtin_clz", "__builtin_clzl", "__builtin_clzll", "__builtin_ctz", "__builtin_ctzl",
   "__builtin_ctzll", "__builtin_popcount", "__builtin_popcountl", "__builtin_popcountll",
   "__builtin_fabs", "__builtin_sqrt", "__builtin_memcpy", "__builtin_add_overflow",
   "__builtin_sub_overflow", "__builtin_mul_overflow"]

/-- The language features reported by `__has_feature` and
`__has_extension`. -/
def supportedFeatures : List String :=
  ["c_alignas", "c_alignof", "c_generic_selections", "c_static_assert"]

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

def hasBuiltin (name : String) : Nat :=
  if supportedBuiltins.contains name then 1 else 0

def hasFeature (name : String) : Nat :=
  if supportedFeatures.contains (normaliseAttribute name) then 1 else 0

end LeanCFrontend.InternalCpp
