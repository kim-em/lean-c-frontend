/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Harness
import LeanCFrontend
import LeanCFrontendEmbed

/-!
Proofs of `WellTyped` that share a header (issue #273), as
docs/INTERFACE.md, *Proofs by reduction*, describes: the parts of a header
program `Hdr` (a unit that only includes the header) are proved once; for
each unit `U` that includes the header, `Hdr ≤ U` is checked by reduction
(`Check.extends_of_check`), and so is `Check.ConstsExtend Hdr U`; the
parts of `U` after the end of `Hdr`'s lists are proved; and
`Check.wellTyped_of_extends` assembles `WellTyped` of `U`. Everything is
checked by the kernel (`decide +kernel`) when this module is built, within
a bound on its work (`maxHeartbeats`).

The header is a file the units include (`Env.files`), not text pasted into
them: a declaration records the SHA-256 of the file it is in
(`DeclLoc.provenance`), so the header's declarations are the same in every
unit only if they come from the same file. They also record positions,
whose offsets count bytes of the preprocessed unit: here every unit is
`<input>`, and includes the header first (`positionsCount` below).
-/

namespace LeanCFrontendTests.KernelExtendsTests

open Lean Elab Term LeanCFrontend LeanCFrontend.Ast LeanCFrontend.Check

/-- The header the units share, as the file `pair.h`. -/
def pairH : String := "struct pair { int a, b; };
enum mode { M0, M1 = 4 };
static int hits;
static inline int sum(struct pair p) { hits++; return p.a + p.b; }
static inline const char *name(void) { return \"pair\"; }
int ext(int);
"

/-- The default environment (x86_64-linux) with the header `pair.h`. -/
def pairEnv : LeanCFrontend.Env := (LeanCFrontend.Env.ofOptions {}).addTextFile "pair.h" pairH

/-- The program of the source text `src`, in `pairEnv`. -/
def elabPair (src : String) : Except (Array Diagnostic) Program :=
  (·.program) <$> elaborate pairEnv src

/-- `c_freeze_pair% "src"`: the frozen literal of `elabPair src`. -/
syntax (name := cFreezePair) "c_freeze_pair% " str : term

@[term_elab cFreezePair] def elabCFreezePair : TermElab := fun stx _ => do
  let some src := stx[1].isStrLit? | throwUnsupportedSyntax
  match elabPair src with
  | .ok p => return Embed.freezeLit p
  | .error ds => throwError "c_freeze_pair%: {ds.toList.map (·.render)}"

/-- `frozen_pair x := "src"`: `xSrc`, the source text, and `x`, the frozen
literal of its program (`c_freeze_pair%`). -/
syntax (name := frozenPair) "frozen_pair " ident " := " str : command

@[command_elab frozenPair] def elabFrozenPair : Command.CommandElab := fun stx => do
  let id : Ident := ⟨stx[1]⟩
  let src : StrLit := ⟨stx[3]⟩
  let srcId := mkIdent (id.getId.appendAfter "Src")
  Command.elabCommand (← `(def $srcId : String := $src))
  Command.elabCommand (← `(def $id : Program := c_freeze_pair% $src))

-- The header program: the header alone.
frozen_pair hdr := "#include \"pair.h\"
"

-- A unit with a function that calls the header's.
frozen_pair unit1 := "#include \"pair.h\"
int f(int x) { struct pair q = { x, 1 }; return sum(q) + ext(x); }
"

-- A unit with an object of its own, and a function that uses the
-- header's string, enumerator and functions.
frozen_pair unit2 := "#include \"pair.h\"
static int calls;
int g(void) { calls++; return name()[0] + M1 + ext(2); }
"

-- A unit that defines the function the header declares: its program
-- replaces the header's declaration, so it does not extend `hdr`.
frozen_pair unit3 := "#include \"pair.h\"
int ext(int x) { return x; }
"

-- A unit with a named constant.
frozen_pair unit4 := "#include \"pair.h\"
static const int k = 3;
int h(void) { return k + ext(k); }
"

-- A unit with a struct of its own.
frozen_pair unit5 := "#include \"pair.h\"
struct other { int z; };
int k(struct other *o) { return o->z + ext(o->z); }
"

/-! ## The header's parts, once -/

set_option maxHeartbeats 4000 in
theorem hdr_globals : GlobalsFrom .x86_64_linux hdr 0 :=
  globalsFrom_step (n := 64) (by decide +kernel) (globalsFrom_done (by decide +kernel))

set_option maxHeartbeats 4000 in
theorem hdr_functions : FunctionsFrom .x86_64_linux hdr 0 :=
  functionsFrom_step (n := 64) (by decide +kernel) (functionsFrom_done (by decide +kernel))

theorem hdr_sharedGlobals : SharedGlobalsFrom .x86_64_linux hdr 0 :=
  sharedGlobalsFrom_done (by decide +kernel)

theorem hdr_sharedFunctions : SharedFunctionsFrom .x86_64_linux hdr 0 :=
  sharedFunctionsFrom_done (by decide +kernel)

/-! ## Each unit: the extension, by reduction, and its own parts -/

set_option maxHeartbeats 4000 in
theorem unit1_extends : hdr ≤ unit1 := extends_of_check (by decide +kernel)

set_option maxHeartbeats 4000 in
theorem unit2_extends : hdr ≤ unit2 := extends_of_check (by decide +kernel)

set_option maxHeartbeats 4000 in
theorem unit1_wellTyped : WellTyped .x86_64_linux unit1 :=
  wellTyped_of_extends unit1_extends (constsExtend_of_check (by decide +kernel)) (by decide +kernel)
    hdr_globals hdr_functions hdr_sharedGlobals hdr_sharedFunctions
    (globalsFrom_done (by decide +kernel))
    (functionsFrom_step (n := 64) (by decide +kernel) (functionsFrom_done (by decide +kernel)))
    (sharedGlobalsFrom_done (by decide +kernel)) (sharedFunctionsFrom_done (by decide +kernel))

set_option maxHeartbeats 4000 in
theorem unit2_wellTyped : WellTyped .x86_64_linux unit2 :=
  wellTyped_of_extends unit2_extends (constsExtend_of_check (by decide +kernel)) (by decide +kernel)
    hdr_globals hdr_functions hdr_sharedGlobals hdr_sharedFunctions
    (globalsFrom_step (n := 64) (by decide +kernel) (globalsFrom_done (by decide +kernel)))
    (functionsFrom_step (n := 64) (by decide +kernel) (functionsFrom_done (by decide +kernel)))
    (sharedGlobalsFrom_done (by decide +kernel)) (sharedFunctionsFrom_done (by decide +kernel))

/-- The units' own parts are those after the header's: one function each,
and in `unit2` one object. -/
example : hdr.functions.size = 3 ∧ unit1.functions.size = 4 ∧ unit2.functions.size = 4 ∧
    hdr.globals.size = 1 ∧ unit1.globals.size = 1 ∧ unit2.globals.size = 2 := by
  decide +kernel

set_option maxHeartbeats 4000 in
/-- The check rejects the unit that defines the header's function. -/
example : checkExtends hdr unit3 = false := by decide +kernel

set_option maxHeartbeats 4000 in
/-- A unit that adds a struct of its own: its composites extend the
header program's, but the type tables must be equal. With the header's
composites, the rest of it extends the header program. -/
example : listSame Composite.same (unit5.composites.toList.take hdr.composites.size)
      hdr.composites.toList = true ∧
    hdr.composites.size < unit5.composites.size ∧ checkExtends hdr unit5 = false ∧
    checkExtends hdr { unit5 with composites := hdr.composites } = true := by
  decide +kernel

set_option maxHeartbeats 4000 in
/-- A unit that adds a named constant extends the header, but
`ConstsExtend` fails for it: an address constant of the header could read
the constant (`Check.ConstsExtend`), so the header's objects are proved
again for it. -/
example : checkExtends hdr unit4 = true ∧ checkConstsExtend hdr unit4 = false := by
  decide +kernel

/-! ## At run time -/

def literalsEvaluate : TestCase :=
  { name := "the units' literals evaluate to their programs, and the check agrees"
    run := pure <|
      match elabPair hdrSrc, elabPair unit1Src, elabPair unit2Src, elabPair unit3Src,
          elabPair unit4Src, elabPair unit5Src with
      | .ok h, .ok a, .ok b, .ok c, .ok d, .ok e =>
        if !(h == hdr && a == unit1 && b == unit2 && c == unit3 && d == unit4 && e == unit5) then
          some "a literal differs from its value"
        else if !(checkExtends h a && checkExtends h b && !checkExtends h c && checkExtends h d &&
            !checkExtends h e) then
          some "checkExtends differs from the kernel's value"
        else none
      | _, _, _, _, _, _ => some "elaboration failed" }

/-- The header's positions count bytes of the preprocessed unit, which
starts with a line marker naming the primary file: a unit named `u1.c`
does not extend the header program of `<input>`, one named `unit1.c` (of
the same length) does. -/
def positionsCount : TestCase :=
  { name := "a unit extends the header program only if the header's positions agree"
    run := pure <|
      match (·.program) <$> elaborate pairEnv unit1Src (file := "u1.c"),
          (·.program) <$> elaborate pairEnv unit1Src (file := "unit1.c") with
      | .ok a, .ok b =>
        if checkExtends hdr a then some "the unit named u1.c extends the header program"
        else if !checkExtends hdr b then some "the unit named unit1.c does not extend the header program"
        else none
      | _, _ => some "elaboration failed" }

def suites : List (String × List TestCase) :=
  [("shared headers by reduction (#273)", [literalsEvaluate, positionsCount])]

end LeanCFrontendTests.KernelExtendsTests
