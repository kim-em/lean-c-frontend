/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.KernelExtends

/-!
Units on a header program by construction (issue #409), as
docs/INTERFACE.md, *Units on a header program*, describes, on the header
and units of `KernelExtends`: each unit is frozen as `hdr.extend tail`
(`Ast.Program.extend`), with the header program `hdr` a constant of its
own and only the tail in the unit's literal; the header's summary is
frozen too, and `HeaderOK` is proved once from the header's parts; each
unit's `WellTyped` (`Check.wellTyped_extend`) then needs only the tail's
facts (`checkTail`, decided over the tail and the summary) and the tail's
own chunks. Everything is checked by the kernel (`decide +kernel`) when
this module is built, within a bound on its work (`maxHeartbeats`).
-/

namespace LeanCFrontendTests.KernelHeaderTests

open Lean Elab Term LeanCFrontend LeanCFrontend.Ast LeanCFrontend.Check
open LeanCFrontendTests.KernelExtendsTests

/-- `c_tail_pair% "src"`: the frozen literal of the tail of `elabPair src`
on the header program of `hdrSrc` (`Check.tailOf?`), checked against the
unit; an error says why the unit does not extend the header program. -/
syntax (name := cTailPair) "c_tail_pair% " str : term

@[term_elab cTailPair] def elabCTailPair : TermElab := fun stx _ => do
  let some src := stx[1].isStrLit? | throwUnsupportedSyntax
  match elabPair hdrSrc, elabPair src with
  | .ok h, .ok u =>
    match tailOf? h u with
    | .ok t =>
      unless Pinned.sameProgram (h.extend t) u do throwError "c_tail_pair%: the tail does not give the unit"
      return Embed.freezeLit t
    | .error why => throwError "c_tail_pair%: {why}"
  | _, _ => throwError "c_tail_pair%: elaboration failed"

/-- The summary of the header program, frozen. -/
syntax (name := cSummaryPair) "c_summary_pair%" : term

@[term_elab cSummaryPair] def elabCSummaryPair : TermElab := fun _ _ => do
  match elabPair hdrSrc with
  | .ok h => return Embed.freezeLit (HeaderSummary.of h)
  | .error _ => throwError "c_summary_pair%: elaboration failed"

def hdrSummary : HeaderSummary := c_summary_pair%

/-! ## The header program, once -/

set_option maxHeartbeats 4000 in
theorem hdr_ok : HeaderOK .x86_64_linux hdr hdrSummary :=
  headerOK_of_parts (by decide +kernel) (by decide +kernel) hdr_globals hdr_functions hdr_sharedGlobals
    hdr_sharedFunctions

/-! ## Each unit: its tail, frozen, and its own parts -/

def tail1 : Tail := c_tail_pair% "#include \"pair.h\"
int f(int x) { struct pair q = { x, 1 }; return sum(q) + ext(x); }
"

def tail2 : Tail := c_tail_pair% "#include \"pair.h\"
static int calls;
int g(void) { calls++; return name()[0] + M1 + ext(2); }
"

-- A unit with a named constant: the header's objects are proved again for
-- it (`ConstsExtend` fails).
def tail4 : Tail := c_tail_pair% "#include \"pair.h\"
static const int k = 3;
int h(void) { return k + ext(k); }
"

set_option maxHeartbeats 2000 in
theorem unit1_wellTyped : WellTyped .x86_64_linux (hdr.extend tail1) :=
  wellTyped_extend hdr_ok (by decide +kernel) (by decide +kernel) (tailGlobalsFrom_done (by decide +kernel))
    (tailFunctionsFrom_step (n := 64) (by decide +kernel) (tailFunctionsFrom_done (by decide +kernel)))
    (tailSharedGlobalsFrom_done (by decide +kernel)) (tailSharedFunctionsFrom_done (by decide +kernel))

set_option maxHeartbeats 2000 in
theorem unit2_wellTyped : WellTyped .x86_64_linux (hdr.extend tail2) :=
  wellTyped_extend hdr_ok (by decide +kernel) (by decide +kernel)
    (tailGlobalsFrom_step (n := 64) (by decide +kernel) (tailGlobalsFrom_done (by decide +kernel)))
    (tailFunctionsFrom_step (n := 64) (by decide +kernel) (tailFunctionsFrom_done (by decide +kernel)))
    (tailSharedGlobalsFrom_done (by decide +kernel)) (tailSharedFunctionsFrom_done (by decide +kernel))

set_option maxHeartbeats 4000 in
theorem unit4_wellTyped : WellTyped .x86_64_linux (hdr.extend tail4) :=
  wellTyped_extend_of_globals hdr_ok (by decide +kernel)
    (headerGlobalsFrom_step (n := 64) (by decide +kernel) (headerGlobalsFrom_done (by decide +kernel))).all
    (headerSharedGlobalsFrom_done (by decide +kernel)).all
    (tailGlobalsFrom_step (n := 64) (by decide +kernel) (tailGlobalsFrom_done (by decide +kernel)))
    (tailFunctionsFrom_step (n := 64) (by decide +kernel) (tailFunctionsFrom_done (by decide +kernel)))
    (tailSharedGlobalsFrom_done (by decide +kernel)) (tailSharedFunctionsFrom_done (by decide +kernel))

/-- The named constant fails `checkTailConsts`, and the rest of the tail's
facts hold. -/
example : checkTailConsts tail4 = false ∧ checkTail .x86_64_linux hdrSummary hdr tail4 = true := by
  decide +kernel

/-! ## Tails that `checkTail` refuses -/

/-- A tail with a function of a symbol of the header's (`ext`): its
symbols are not fresh against the summary. -/
def tailDupSymbol : Tail := { tail1 with functions := tail1.functions ++ hdr.functions.extract 2 3 }

/-- A tail with a thread-local object, which `H ≤ H.extend T` rules out. -/
def tailThreadLocal : Tail :=
  { tail2 with globals := tail2.globals.map fun g => { g with threadLocal := true } }

set_option maxHeartbeats 2000 in
example : (hdr.functions.extract 2 3).map (·.symbol) = #["ext"] ∧
    checkTail .x86_64_linux hdrSummary hdr tailDupSymbol = false ∧
    checkTail .x86_64_linux hdrSummary hdr tailThreadLocal = false := by
  decide +kernel

/-! ## At run time -/

/-- The tail finder: the units that extend the header program give their
tails, the others say why not (`unit3` defines the header's `ext`,
`unit5` adds a struct), and the compiled `checkTail` agrees with the
kernel's. -/
def tails : TestCase :=
  { name := "tailOf? splits the units that extend the header program, and says why the others do not"
    run := pure <|
      match elabPair hdrSrc, elabPair unit1Src, elabPair unit3Src, elabPair unit5Src with
      | .ok h, .ok a, .ok c, .ok e =>
        match tailOf? h a, tailOf? h c, tailOf? h e with
        | .ok t, .error w3, .error w5 =>
          if !(h.extend t == a && t == tail1 && h.extend tail2 == unit2 && h.extend tail4 == unit4) then
            some "a frozen tail does not give its unit"
          else if !((w3.splitOn "'ext'").length > 1) then some s!"unit3's reason does not name ext: {w3}"
          else if !((w5.splitOn "struct").length > 1) then some s!"unit5's reason does not name a struct: {w5}"
          else if !(checkTail .x86_64_linux (HeaderSummary.of h) h t && checkTailConsts t &&
              !checkTail .x86_64_linux (HeaderSummary.of h) h tailDupSymbol &&
              checkHeader h (HeaderSummary.of h)) then
            some "the compiled checkTail or checkHeader differs from the kernel's"
          else none
        | _, _, _ => some "tailOf? accepts unit3 or unit5, or refuses unit1"
      | _, _, _, _ => some "elaboration failed" }

/-- A unit named `u1.c`, a primary file name of another length than the
header program's `<input>`, extends the header program: positions count
bytes of each file's own text (#402), so the header's are the same in
both. Before #402 they counted from the unit's start, and `tailOf?`
refused the unit. -/
def positionsReason : TestCase :=
  { name := "tailOf? splits a unit whose primary file's name has another length (#402)"
    run := pure <|
      match elabPair hdrSrc, (·.program) <$> elaborate pairEnv unit1Src (file := "u1.c") with
      | .ok h, .ok a =>
        match tailOf? h a with
        | .ok t => if Pinned.sameProgram (h.extend t) a then none else some "the header program extended is not the unit"
        | .error w => some s!"the unit named u1.c does not extend the header program: {w}"
      | _, _ => some "elaboration failed" }

/-- A unit that adds a thread-local object or an undefined weak symbol does
not extend the header program (`Extends.newGlobals`, `Extends.newFunctions`),
although its declarations follow the header's: `tailOf?` refuses it, and
says why. -/
def unsharable : TestCase :=
  { name := "tailOf? refuses thread-local and undefined weak additions"
    run := pure <|
      let units := [("#include \"pair.h\"\n_Thread_local int tl;\nint t(void) { return tl; }\n",
          "thread-local object 'tl'"),
        ("#include \"pair.h\"\n__attribute__((weak)) extern int wo;\nint t(void) { return wo; }\n",
          "undefined weak object 'wo'"),
        ("#include \"pair.h\"\n__attribute__((weak)) int wk(int);\nint t(void) { return wk(1); }\n",
          "undefined weak function 'wk'")]
      match elabPair hdrSrc with
      | .error _ => some "the header program does not elaborate"
      | .ok h => units.findSome? fun (src, why) =>
        match elabPair src with
        | .error ds => some s!"does not elaborate: {src}: {ds.toList.map (·.render)}"
        | .ok u => match tailOf? h u with
          | .ok _ => some s!"tailOf? accepts {src}"
          | .error w => if (w.splitOn why).length > 1 then none else some s!"reason for {src}: {w}" }

/-- A tail with a chain of 48 typedefs, each a function pointer type that
takes and returns the one before (`typedef T0 (*T1)(T0, T0);`), whose
types share their components: the compiled `checkTail` accepts it,
deciding the typedefs' types through the memo `tailTypes`, once per node,
as `checkProgramFacts` does (`globalTypes`). -/
def sharedTypedefs : TestCase :=
  { name := "the compiled checkTail decides shared typedef types once per node"
    run := pure <|
      let chain := (List.range 48).foldl (fun acc i => acc ++ s!"typedef T{i} (*T{i+1})(T{i}, T{i});\n") ""
      match elabPair hdrSrc, elabPair ("#include \"pair.h\"\ntypedef int T0;\n" ++ chain) with
      | .ok h, .ok u =>
        match tailOf? h u with
        | .ok t => if checkTail .x86_64_linux (HeaderSummary.of h) h t then none else some "checkTail refuses the tail"
        | .error w => some s!"tailOf? refuses the unit: {w}"
      | _, _ => some "elaboration failed" }

def suites : List (String × List TestCase) :=
  [("units on a header program by construction (#409)", [tails, positionsReason, unsharable, sharedTypedefs])]

end LeanCFrontendTests.KernelHeaderTests
