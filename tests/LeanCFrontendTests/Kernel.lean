/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Harness
import LeanCFrontend
import LeanCFrontendEmbed

/-!
Properties of frozen programs decided by kernel reduction (issue #253):
`decide +kernel` on the literal that `include_c` gives (`Embed.freezeLit`,
here of a program elaborated from a string; `tests/embed/run.sh` does it on
`include_c` itself), with no `native_decide` and so no axiom beyond the
standard ones. Each is checked when this module is built, within a bound on
the kernel's work (`maxHeartbeats`, which the kernel counts too): sizes and
names, equality of types (`BEq`), and the checker's acceptance, which gives
`WellTyped` (`Check.wellTyped_of_isOk`), and its rejection of a mutated
program. The runtime test checks that the literal evaluates to the
elaborated program.
-/

namespace LeanCFrontendTests.KernelTests

open Lean Elab Term LeanCFrontend LeanCFrontend.Ast LeanCFrontend.Check

/-- `c_freeze% "src"`: the frozen literal of the program `elaborateOpts {}`
gives for the source text `src` (the default options: x86_64-linux). -/
syntax (name := cFreeze) "c_freeze% " str : term

@[term_elab cFreeze] def elabCFreeze : TermElab := fun stx _ => do
  let some src := stx[1].isStrLit? | throwUnsupportedSyntax
  match elaborateOpts {} src with
  | .ok p => return Embed.freezeLit p
  | .error ds => throwError "c_freeze%: {ds.toList.map (·.render)}"

/-- `frozen_c x := "src"`: `xSrc`, the source text, and `x`, the frozen
literal of its program (`c_freeze%`). -/
syntax (name := frozenC) "frozen_c " ident " := " str : command

@[command_elab frozenC] def elabFrozenC : Command.CommandElab := fun stx => do
  let id : Ident := ⟨stx[1]⟩
  let src : StrLit := ⟨stx[3]⟩
  let srcId := mkIdent (id.getId.appendAfter "Src")
  Command.elabCommand (← `(def $srcId : String := $src))
  Command.elabCommand (← `(def $id : Program := c_freeze% $src))

frozen_c tiny := "int add(int a, int b) { return a + b; }
int main(void) { return add(1, 2); }
"

-- Globals, a bit-field, static initialisers, a string, an enum, a
-- typedef, loops, `switch`, a variable length array, `goto`, floating
-- arithmetic and a designated initialiser.
frozen_c rich := "struct point { int x, y; unsigned flag : 3; };
static const struct point origin = { 0, 0, 1 };
int table[4] = { 1, 2, 3, 4 };
const char *greeting = \"hello\";
static int counter;
enum color { RED, GREEN = 5, BLUE };
typedef unsigned long size_type;
int sum(const int *a, size_type n) {
  int s = 0;
  for (size_type i = 0; i < n; i++) s += a[i];
  return s;
}
int classify(int c) {
  switch (c) {
  case 0: return RED;
  case 1: case 2: return GREEN;
  case 10: return BLUE;
  default: break;
  }
  return -1;
}
int vla(int n) {
  int a[n];
  for (int i = 0; i < n; i++) a[i] = i;
  return a[n - 1];
}
double scale(double d) { return d * 2.5 + (float)1.0f; }
int loop(int n) {
  int k = 0;
again:
  if (k < n) { k++; goto again; }
  struct point p = { .x = k, .y = n };
  p.flag = 2;
  counter += p.x + p.flag;
  return p.x + origin.y + table[2] + (greeting[0] == 'h');
}
int main(void) { return sum(table, 4) + classify(2) + vla(3) + loop(5) + (int)scale(1.0); }
"

/-! ## Sizes, names and types -/

set_option maxHeartbeats 1000 in
example : tiny.functions.size = 2 := by decide +kernel

set_option maxHeartbeats 1000 in
example : tiny.functions.map (·.name) = #["add", "main"] := by decide +kernel

set_option maxHeartbeats 1000 in
example : tiny.functions[0]!.type.params = [.ofType (.int .int), .ofType (.int .int)] := by
  decide +kernel

set_option maxHeartbeats 1000 in
example : (tiny.functions[0]!.type.ret == .ofType (.int .int)) = true := by decide +kernel

set_option maxHeartbeats 1000 in
example : (tiny.functions[0]!.type == tiny.functions[1]!.type) = false := by decide +kernel

set_option maxHeartbeats 1000 in
example : rich.functions.map (·.name) = #["sum", "classify", "vla", "scale", "loop", "main"] := by
  decide +kernel

set_option maxHeartbeats 1000 in
example : (rich.globals.map (·.name)).toList ⊆ ["origin", "table", "greeting", "counter"] := by
  decide +kernel

-- (The first composite is the builtin `__va_list_tag`.)
set_option maxHeartbeats 1000 in
example : rich.composites.map (fun c => c.tag) = #[some "__va_list_tag", some "point"] := by
  decide +kernel

set_option maxHeartbeats 1000 in
example : rich.composites[1]!.members.map (·.name) = #[some "x", some "y", some "flag"] := by
  decide +kernel

/-! ## The checker -/

set_option maxHeartbeats 2000 in
theorem tiny_wellTyped : WellTyped .x86_64_linux tiny := wellTyped_of_isOk (by decide +kernel)

set_option maxHeartbeats 10000 in
theorem rich_wellTyped : WellTyped .x86_64_linux rich := wellTyped_of_isOk (by decide +kernel)

set_option maxHeartbeats 1000 in
/-- The checker's rejection reduces as well: the program is not for
aarch64. -/
example : (checkWellTyped .aarch64_linux tiny).isOk = false := by decide +kernel

set_option maxHeartbeats 2000 in
/-- A mutation (the first function's parameter count) that the checker
rejects. -/
example : (checkWellTyped .x86_64_linux { tiny with
    functions := tiny.functions.modify 0 fun f => { f with type := .mk f.type.ret [] false true } }).isOk =
    false := by
  decide +kernel

/-! ## At run time -/

def literalsEvaluate : TestCase :=
  { name := "frozen literals evaluate to the elaborated programs"
    run := pure <|
      match elaborateOpts {} tinySrc, elaborateOpts {} richSrc with
      | .ok t, .ok r => if t == tiny && r == rich then none else some "a literal differs from its program"
      | _, _ => some "elaboration failed" }

def suites : List (String × List TestCase) := [("kernel reduction (#253)", [literalsEvaluate])]

end LeanCFrontendTests.KernelTests
