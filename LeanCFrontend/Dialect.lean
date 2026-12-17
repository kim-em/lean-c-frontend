/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/

/-!
# Language dialects

`-std=c99|c11|c17|c23` selects an ISO dialect, and
`-std=gnu99|gnu11|gnu17|gnu23` the same dialect with the GNU extensions
enabled. The default is `gnu17`.
-/

namespace LeanCFrontend

/-- The ISO base language of a dialect. -/
inductive Standard where
  /-- C99 (ISO/IEC 9899:1999): no C11 keywords or C11 features, except as
  GCC accepts them (`docs/DIALECTS.md`, *C99*). -/
  | c99
  | c11
  | c17
  | c23
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable, Ord

/-- A dialect: an ISO base language, with or without GNU extensions. -/
structure Dialect where
  std : Standard
  gnu : Bool
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

namespace Dialect

/-- The default dialect, `gnu17`. -/
def default : Dialect := { std := .c17, gnu := true }

/-- Every dialect, in a fixed order. -/
def all : List Dialect :=
  [⟨.c99, false⟩, ⟨.c11, false⟩, ⟨.c17, false⟩, ⟨.c23, false⟩, ⟨.c99, true⟩, ⟨.c11, true⟩,
   ⟨.c17, true⟩, ⟨.c23, true⟩]

/-- The `-std=` spelling of the dialect, as accepted by this frontend. -/
def name (d : Dialect) : String :=
  let base := match d.std with
    | .c99 => "99"
    | .c11 => "11"
    | .c17 => "17"
    | .c23 => "23"
  (if d.gnu then "gnu" else "c") ++ base

instance : ToString Dialect := ⟨name⟩

/-- Parse a `-std=` value. `c18`/`gnu18` are accepted as synonyms for
`c17`/`gnu17`, `c9x`/`gnu9x` for `c99`/`gnu99`, and `c2x`/`gnu2x` for
`c23`/`gnu23`, as in GCC. -/
def parse? : String → Option Dialect
  | "c99" | "c9x" | "iso9899:1999" | "iso9899:199x" => some ⟨.c99, false⟩
  | "gnu99" | "gnu9x" => some ⟨.c99, true⟩
  | "c11" | "iso9899:2011" => some ⟨.c11, false⟩
  | "c17" | "c18" | "iso9899:2017" | "iso9899:2018" => some ⟨.c17, false⟩
  | "c23" | "c2x" => some ⟨.c23, false⟩
  | "gnu11" => some ⟨.c11, true⟩
  | "gnu17" | "gnu18" => some ⟨.c17, true⟩
  | "gnu23" | "gnu2x" => some ⟨.c23, true⟩
  | _ => none

/-- The value of `__STDC_VERSION__` in this dialect (C11 6.10.8.1, C17
6.10.8.1, C23 6.10.10.2). -/
def stdcVersion (d : Dialect) : Nat :=
  match d.std with
  | .c99 => 199901
  | .c11 => 201112
  | .c17 => 201710
  | .c23 => 202311

/-- The candidate `-std=` flags for the host preprocessor, in order of
preference. For C23 the external preprocessor uses `-std=c23`/`-std=gnu23`
when the host accepts it (GCC 15 does; GCC 11, GCC 13 and Clang 15 do
not), and otherwise `-std=c2x`/`-std=gnu2x`. -/
def hostStdFlags (d : Dialect) : List String :=
  let pre := if d.gnu then "-std=gnu" else "-std=c"
  match d.std with
  | .c99 => [pre ++ "99"]
  | .c11 => [pre ++ "11"]
  | .c17 => [pre ++ "17"]
  | .c23 => [pre ++ "23", pre ++ "2x"]

/-- Whether the C11 keywords and features (`_Static_assert`, `_Noreturn`,
`_Alignas`, `_Alignof`, `_Generic`, `_Atomic`, `_Thread_local`, anonymous
structures and unions, the redefinition of a typedef) are part of the
dialect's standard: in C11 and later. In C99 GCC accepts them as
extensions, which `-pedantic` diagnoses. -/
def hasC11 (d : Dialect) : Bool := d.std != .c99

/-- Whether the C11 `u`, `U` and `u8` prefixes of string literals and the
`u` and `U` prefixes of character constants are recognised: in C11 and
later, and in `gnu99` (GCC lexes them as identifiers in `c99`). -/
def hasUnicodeLiterals (d : Dialect) : Bool := d.std != .c99 || d.gnu

end Dialect

end LeanCFrontend
