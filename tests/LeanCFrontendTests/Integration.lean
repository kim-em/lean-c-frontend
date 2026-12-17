/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Harness
import LeanCFrontend
import LeanCFrontend.Integration.Fixture

/-!
# The integration fixture (`docs/INTERFACE.md`, *Integration fixture*)

For each fixture in `tests/integration/` and each of its translation units,
the hand-built AST of `LeanCFrontend.Integration.Fixture`:
- passes the checker;
- is exactly what the elaborator produces from the file, lexed without
  preprocessing (the files have no directives, so positions are positions
  in the file);
- has the same declarations, tables and static data, under the
  normalisation of `--emit=decls`, as the file through the whole pipeline
  (the default preprocessor, the built-in one).

The units, linked (`LeanCFrontend.Link.link`, as `lean-cfront --run a.c b.c`
links them), pass the checker, and the interpreter's
observations are exactly those of the fixture's `expected` file (or, for a
fixture with assembly, which the interpreter does not run, all
`unsupported asm`).
`tests/integration/run.sh` checks the same file against GCC and the
`--emit=c` round trip. The tests run from the repository root.
-/

namespace LeanCFrontendTests.IntegrationTests

open LeanCFrontend LeanCFrontend.Ast

def fixtures : List (String × Array (String × Program)) :=
  [("fixture", Integration.Fixture.stage1), ("fixture-m9", Integration.Fixture.stage2),
   ("fixture-m10", Integration.Fixture.stage3), ("fixture-m13", Integration.Fixture.stage4)]

/-- The fixtures the interpreter cannot run, with what it reports instead
of the expected observations: it does not execute assembly (PLAN.md,
*Statements: Inline assembly*). -/
def interpUnsupported : List (String × String) := [("fixture-m13", "unsupported asm")]

def dir (fx : String) : System.FilePath := "tests" / "integration" / fx

/-- Elaborate `src` as the file `name`, lexed without preprocessing. -/
def elabRaw (name src : String) : Program × Array Diagnostic :=
  let opts : Options := {}
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect name src
  let (p, ds2) := Elab.elaborate opts sys tu
  (p, ds ++ ds2)

/-! ## Expected observations

The `expected` file lists the results a correct build may give, each as a
line `exit N` (or `abort`) and a line with its stdout as a double-quoted
string with `\n`, `\t`, `\\`, `\"` and `\xHH` escapes (the format of
`tests/interp/progs/*.expect`). -/

def hexVal (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- The bytes of a quoted stdout line (only ASCII between the escapes). -/
def unquote (s : String) : Except String ByteArray := do
  let cs : List Char := (s.trimAscii.toString).toList
  let some inner := (if cs.head? == some '"' && cs.getLast? == some '"' && cs.length ≥ 2
      then some (cs.drop 1 |>.dropLast) else none)
    | throw s!"not a quoted string: {s}"
  let rec go : List Char → ByteArray → Except String ByteArray
    | [], acc => pure acc
    | '\\' :: 'n' :: r, acc => go r (acc.push 10)
    | '\\' :: 't' :: r, acc => go r (acc.push 9)
    | '\\' :: '\\' :: r, acc => go r (acc.push 92)
    | '\\' :: '"' :: r, acc => go r (acc.push 34)
    | '\\' :: 'x' :: h :: l :: r, acc =>
      match hexVal h, hexVal l with
      | some a, some b => go r (acc.push (a * 16 + b).toUInt8)
      | _, _ => throw s!"bad escape in {s}"
    | '\\' :: _, _ => throw s!"unsupported escape in {s}"
    | c :: r, acc => if c.toNat < 128 then go r (acc.push c.toNat.toUInt8) else throw s!"non-ASCII in {s}"
  go inner .empty

def parseExpected (text : String) : Except String (Array (String × ByteArray)) := do
  let ls := (text.splitOn "\n").filter (!·.trimAscii.toString.isEmpty) |>.toArray
  if ls.size % 2 != 0 || ls.isEmpty then throw "the expected file has pairs of lines"
  let mut out := #[]
  for i in [0:ls.size / 2] do
    out := out.push (ls[2 * i]!.trimAscii.toString, ← unquote ls[2 * i + 1]!)
  return out

def sameObs (a b : String × ByteArray) : Bool := a.1 == b.1 && a.2.data == b.2.data

/-! ## The tests -/

def unitTests (fx : String) (name : String) (hand : Program) : List TestCase :=
  [{ name := s!"{fx}/{name}: the hand-built AST passes the checker", run := pure <|
       match Check.checkWellTyped Target.x86_64_linux hand with
       | .ok () => none
       | .error e => some s!"{e}" },
   { name := s!"{fx}/{name}: the elaborator produces the hand-built AST", run := do
       let src ← IO.FS.readFile (dir fx / name)
       let (p, ds) := elabRaw name src
       if !ds.isEmpty then return some s!"diagnostics: {ds.map (·.message)}"
       if p == hand then return none
       return some s!"they differ; the elaborator gives\n{(repr p).pretty}" },
   { name := s!"{fx}/{name}: the pipeline gives the hand-built declarations and data", run := do
       let .ok env ← ExternalCpp.probeChecked {} | return some "probeChecked failed"
       let (ds, p?) ← elaborateFile env {} (dir fx / name).toString
       let some p := p? | return some s!"elaboration failed: {ds.map (·.message)}"
       if !ds.isEmpty then return some s!"diagnostics: {ds.map (·.message)}"
       let (got, want) := (Emit.Normal.decls Target.x86_64_linux p, Emit.Normal.decls Target.x86_64_linux hand)
       if got == want then return none
       return some s!"--emit=decls gives\n{got}\nfor the hand-built AST\n{want}" }]

def runTest (fx : String) (units : Array (String × Program)) : TestCase :=
  { name := s!"{fx}: the linked units, in the interpreter, give the expected observations", run := do
      let p ← match Link.link (units.map (·.2)) with
        | .ok p => pure p
        | .error e => return some s!"link: {e}"
      if let .error e := Check.checkWellTyped Target.x86_64_linux p then
        return some s!"the linked program fails the checker: {e}"
      let expected ← match parseExpected (← IO.FS.readFile (dir fx / "expected")) with
        | .ok e => pure e
        | .error e => return some s!"expected: {e}"
      let r := Interp.run p Target.x86_64_linux {}
      if !r.complete then return some "the exploration is not complete"
      let got := r.observations.map fun o => (o.outcome.render, o.stdout)
      if let some what := interpUnsupported.lookup fx then
        if got.all (·.1.startsWith (what ++ " ")) && !got.isEmpty then return none
        return some s!"observations {got.map (·.1)}, expected only {what}"
      let missing := expected.filter fun e => !got.any (sameObs e)
      let extra := got.filter fun g => !expected.any (sameObs g)
      if missing.isEmpty && extra.isEmpty then return none
      return some s!"observations {got.map (·.1)}, expected {expected.map (·.1)} \
        (stdout {got.map (String.fromUTF8! ·.2)})" }

/-- An unlinked unit does not run: what the other unit defines is missing
(so the interpreter runs are of the linked program). -/
def unlinkedTest : TestCase :=
  { name := "an unlinked unit of the first fixture does not run", run := pure <|
      match (Interp.run Integration.Fixture.Stage1.unitA Target.x86_64_linux {}).observations[0]? with
      | some o => if o.outcome.render.startsWith "exit" then some "it ran" else none
      | none => some "no observation" }

def suites : List (String × List TestCase) :=
  [("integration fixture",
    (fixtures.flatMap fun (fx, units) =>
      (units.toList.flatMap fun (n, p) => unitTests fx n p) ++ [runTest fx units]) ++ [unlinkedTest])]

end LeanCFrontendTests.IntegrationTests
