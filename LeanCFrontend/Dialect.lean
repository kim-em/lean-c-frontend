/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/

/-!
# Language dialects

`-std=c11|c17|c23` selects an ISO dialect, and `-std=gnu11|gnu17|gnu23` the
same dialect with the GNU extensions enabled. The default is `gnu17`.
-/

namespace LeanCFrontend

/-- The ISO base language of a dialect. -/
inductive Standard where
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
  [⟨.c11, false⟩, ⟨.c17, false⟩, ⟨.c23, false⟩, ⟨.c11, true⟩, ⟨.c17, true⟩, ⟨.c23, true⟩]

/-- The `-std=` spelling of the dialect, as accepted by this frontend. -/
def name (d : Dialect) : String :=
  let base := match d.std with
    | .c11 => "11"
    | .c17 => "17"
    | .c23 => "23"
  (if d.gnu then "gnu" else "c") ++ base

instance : ToString Dialect := ⟨name⟩

/-- Parse a `-std=` value. `c18`/`gnu18` are accepted as synonyms for
`c17`/`gnu17`, and `c2x`/`gnu2x` for `c23`/`gnu23`, as in GCC. -/
def parse? : String → Option Dialect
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
  | .c11 => 201112
  | .c17 => 201710
  | .c23 => 202311

/-- The `-std=` flag passed to the host preprocessor. `c2x`/`gnu2x` is used
for C23 because it is accepted by every GCC from version 9 and by Clang. -/
def hostStdFlag (d : Dialect) : String :=
  let base := match d.std with
    | .c11 => "11"
    | .c17 => "17"
    | .c23 => "2x"
  "-std=" ++ (if d.gnu then "gnu" else "c") ++ base

end Dialect

end LeanCFrontend
