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
whose offsets count bytes of the header's own text (#402), so a unit of
another name, or with other text before the `#include`, extends the header
program too (`unit6` below, `positionsAgree`, and `leanHeader`, which does
this for `<lean/lean.h>` with the host's headers).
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
def pairEnv : LeanCFrontend.Env :=
  ((((LeanCFrontend.Env.ofOptions {}).addTextFile "pair.h" pairH).addTextFile "empty.h" "").addTextFile
    "guard.h" "#ifndef GUARD_H\n#define GUARD_H\ntypedef int gint;\n#endif\n").addTextFile
    "wrap.h" "#include \"guard.h\"\ngint wrapped(gint);\nstruct w { gint a; };\n"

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

/-- `c_freeze_pair_as% "file" "src"`: the frozen literal of `elabPair src`,
elaborated as the file `file`. -/
syntax (name := cFreezePairAs) "c_freeze_pair_as% " str str : term

@[term_elab cFreezePairAs] def elabCFreezePairAs : TermElab := fun stx _ => do
  let some file := stx[1].isStrLit? | throwUnsupportedSyntax
  let some src := stx[2].isStrLit? | throwUnsupportedSyntax
  match (·.program) <$> elaborate pairEnv src (file := file) with
  | .ok p => return Embed.freezeLit p
  | .error ds => throwError "c_freeze_pair_as%: {ds.toList.map (·.render)}"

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

/-- The source of `unit6`: another file name than `hdr`'s (`<input>`), and
comments, blank lines, a macro definition and an empty file's `#include`
before the header's. -/
def unit6Src : String := "/* A unit of another name, with text before the header. */

#define UNIT6 1
#include \"empty.h\"
// Its positions are the header's own.
#include \"pair.h\"
int u6(int x) { struct pair q = { x, UNIT6 }; return sum(q) + ext(x); }
"

/-- `unit6Src` elaborated as `u6-a-longer-name.c`, with the empty header
`empty.h` in its environment. -/
def unit6 : Program := c_freeze_pair_as% "u6-a-longer-name.c" "/* A unit of another name, with text before the header. */

#define UNIT6 1
#include \"empty.h\"
// Its positions are the header's own.
#include \"pair.h\"
int u6(int x) { struct pair q = { x, UNIT6 }; return sum(q) + ext(x); }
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
/-- A unit of another name, with other text before the `#include`, extends
the header program (#402): the header's positions do not depend on what
precedes it. -/
theorem unit6_extends : hdr ≤ unit6 := extends_of_check (by decide +kernel)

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

/-- The header's positions count bytes of the header's own text (#402):
units of other names, with other text before the `#include`, extend the
header program. So does a unit that includes, before it, a guarded header
the header includes (`guard.h`, which the header's `#include` then skips),
although the preprocessor then writes the header's first line after a
blank line of its own. -/
def positionsAgree : TestCase :=
  { name := "the header's positions do not depend on the unit's name or on what precedes it"
    run := pure <|
      let el (file src : String) := (·.program) <$> elaborate pairEnv src (file := file)
      match el "u1.c" unit1Src, el "a-much-longer-name-for-unit1.c" unit1Src,
          el "u6-a-longer-name.c" unit6Src, el "w.c" "#include \"wrap.h\"\n",
          el "wrap-user.c" ("// first the guarded header itself\n#include \"guard.h\"\n\n" ++
            "#include \"wrap.h\"\nint f(void) { struct w x = { 1 }; return wrapped(x.a); }\n") with
      | .ok a, .ok b, .ok c, .ok w, .ok u =>
        if !checkExtends hdr a then some "the unit named u1.c does not extend the header program"
        else if !checkExtends hdr b then some "the unit of a longer name does not extend the header program"
        else if !(c == unit6) then some "unit6's literal differs from its value"
        else if !checkExtends w u then
          some "the unit that includes the guarded header first does not extend the header program"
        else if !(a.functions.toList.take hdr.functions.size == hdr.functions.toList &&
            a.composites == hdr.composites) then
          some "the header's declarations differ"
        else none
      | _, _, _, _, _ => some "elaboration failed" }

/-- `<lean/lean.h>`, of the Lean toolchain that runs the tests, with the
host's headers (`Env.probe`), as issue #273 found it: the header program
(`hdr.c`, the header alone) is extended by `fnv.c` and by `h.c`, whose
names have other lengths and which have other text before the header,
`<stddef.h>` included, the header's first (which the header's own
`#include` then skips). -/
def leanHeader : TestCase :=
  { name := "<lean/lean.h> from fnv.c and h.c extends its header program (#273, #402)", run := do
      let out ← IO.Process.output { cmd := "lean", args := #["--print-prefix"] }
      if out.exitCode != 0 then return some "lean --print-prefix failed"
      let inc := (System.FilePath.mk out.stdout.trimAscii.toString / "include").toString
      unless ← (System.FilePath.mk inc / "lean" / "lean.h").pathExists do
        return some s!"no lean/lean.h under {inc}"
      let .ok env ← Env.probe { includeDirs := #[inc] } | return some "probe failed"
      let fnv := "#include <lean/lean.h>
uint32_t fnv1a(const uint8_t *p, size_t n) {
  uint32_t h = 2166136261u;
  for (size_t i = 0; i < n; i++) { h ^= p[i]; h *= 16777619u; }
  return h;
}
"
      let hc := "/* Another unit, with other text before the header. */
#include <stddef.h>

#define H_UNIT 1
#include <lean/lean.h>
static int h(int x) { return x + H_UNIT; }
int hh(void) { return h(2); }
"
      let el (file src : String) : IO (Option Program) := do
        match (← elaborateIO env src file).1 with
        | .ok r => return some r.program
        | .error _ => return none
      let some H ← el "hdr.c" "#include <lean/lean.h>\n" | return some "hdr.c failed"
      let some F ← el "fnv.c" fnv | return some "fnv.c failed"
      let some G ← el "h.c" hc | return some "h.c failed"
      if H.functions.size < 1000 then return some s!"only {H.functions.size} functions in the header program"
      if !checkExtends H F then return some "fnv.c does not extend the header program"
      if !checkExtends H G then return some "h.c does not extend the header program"
      return none }

/-- The same main file after a large header and a small one (a downstream
report on #402): its text has a `#define` of seven lines, six of them
ending in a line splice, which one unit's preprocessed text gives as blank
lines and another's as a line marker, so that unit-wide offsets drifted
by seven bytes across it. Positions count the bytes of each file's text,
without the line markers and the blank lines, so every declaration of the
main file has the same position, offset included, in both units. -/
def multiLineDefine : TestCase :=
  { name := "a main file's positions after a multi-line #define, after a large and a small header (#402)", run := do
      let out ← IO.Process.output { cmd := "lean", args := #["--print-prefix"] }
      if out.exitCode != 0 then return some "lean --print-prefix failed"
      let inc := (System.FilePath.mk out.stdout.trimAscii.toString / "include").toString
      let .ok env ← Env.probe { includeDirs := #[inc] } | return some "probe failed"
      let body := "#define SWAP(a, b) \\
  do { \\
    int t = (a); \\
    (a) = (b); \\
    (b) = t; \\
  } while (0) \\
  /* end */
int after1;
static void sw(int *p, int *q) { SWAP(*p, *q); }
int after2 = 3;
int use(int x, int y) { sw(&x, &y); return x - y + after1 + after2; }
"
      let el (hdr : String) : IO (Option Program) := do
        match (← elaborateIO env (s!"#include {hdr}\n" ++ body) "m.c").1 with
        | .ok r => return some r.program
        | .error _ => return none
      let some S ← el "<stdint.h>" | return some "the unit with <stdint.h> failed"
      let some L ← el "<lean/lean.h>" | return some "the unit with <lean/lean.h> failed"
      -- Without the declarations' provenance: the digests of the two
      -- main files differ, in their first lines.
      let bare (ds : Array DeclLoc) := ds.map ({ · with provenance := none })
      let fns (p : Program) := (p.functions.filter fun f => f.loc.file == "m.c").map fun f =>
        { f with declLocs := bare f.declLocs }
      let objs (p : Program) := (p.globals.filter fun g => g.loc.file == "m.c").map fun g =>
        { g with declLocs := bare g.declLocs }
      if (fns S).size != 2 || (objs S).size != 2 then
        return some s!"{(fns S).size} functions and {(objs S).size} objects of m.c, not 2 and 2"
      if !(fns S == fns L) then return some "the functions of m.c differ"
      if !(objs S == objs L) then return some "the objects of m.c differ"
      return none }

def suites : List (String × List TestCase) :=
  [("shared headers by reduction (#273)", [literalsEvaluate, positionsAgree, leanHeader, multiLineDefine])]

end LeanCFrontendTests.KernelExtendsTests
