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
program. The runtime tests check that the literals evaluate to the
elaborated programs, and that the compiled checker's name tables (`KSet`)
are hash sets only.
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

-- Two bit-fields initialised in one byte: the checker compares the
-- contents by sorting and merging the writes (`contents`, through
-- `initContentsSlow`), with a sort that the kernel reduces.
frozen_c bits := "struct S { unsigned a : 2; unsigned b : 3; };
struct S s = { 1, 3 };
"

/-- `frozen_range% n`: the frozen literal of `Array.range n` (an array
of `n` distinct elements, in `n / 32` and more chunks). -/
syntax (name := frozenRange) "frozen_range% " num : term

@[term_elab frozenRange] def elabFrozenRange : TermElab := fun stx _ => do
  let some n := stx[1].isNatLit? | throwUnsupportedSyntax
  return Embed.freezeLit (Array.range n)

def range1000 : Array Nat := frozen_range% 1000

-- The source of a program of 100 functions `f0` ... `f99`.
frozen_c many := "int f0(void) { return 0; }
int f1(void) { return 1; }
int f2(void) { return 2; }
int f3(void) { return 3; }
int f4(void) { return 4; }
int f5(void) { return 5; }
int f6(void) { return 6; }
int f7(void) { return 7; }
int f8(void) { return 8; }
int f9(void) { return 9; }
int f10(void) { return 10; }
int f11(void) { return 11; }
int f12(void) { return 12; }
int f13(void) { return 13; }
int f14(void) { return 14; }
int f15(void) { return 15; }
int f16(void) { return 16; }
int f17(void) { return 17; }
int f18(void) { return 18; }
int f19(void) { return 19; }
int f20(void) { return 20; }
int f21(void) { return 21; }
int f22(void) { return 22; }
int f23(void) { return 23; }
int f24(void) { return 24; }
int f25(void) { return 25; }
int f26(void) { return 26; }
int f27(void) { return 27; }
int f28(void) { return 28; }
int f29(void) { return 29; }
int f30(void) { return 30; }
int f31(void) { return 31; }
int f32(void) { return 32; }
int f33(void) { return 33; }
int f34(void) { return 34; }
int f35(void) { return 35; }
int f36(void) { return 36; }
int f37(void) { return 37; }
int f38(void) { return 38; }
int f39(void) { return 39; }
int f40(void) { return 40; }
int f41(void) { return 41; }
int f42(void) { return 42; }
int f43(void) { return 43; }
int f44(void) { return 44; }
int f45(void) { return 45; }
int f46(void) { return 46; }
int f47(void) { return 47; }
int f48(void) { return 48; }
int f49(void) { return 49; }
int f50(void) { return 50; }
int f51(void) { return 51; }
int f52(void) { return 52; }
int f53(void) { return 53; }
int f54(void) { return 54; }
int f55(void) { return 55; }
int f56(void) { return 56; }
int f57(void) { return 57; }
int f58(void) { return 58; }
int f59(void) { return 59; }
int f60(void) { return 60; }
int f61(void) { return 61; }
int f62(void) { return 62; }
int f63(void) { return 63; }
int f64(void) { return 64; }
int f65(void) { return 65; }
int f66(void) { return 66; }
int f67(void) { return 67; }
int f68(void) { return 68; }
int f69(void) { return 69; }
int f70(void) { return 70; }
int f71(void) { return 71; }
int f72(void) { return 72; }
int f73(void) { return 73; }
int f74(void) { return 74; }
int f75(void) { return 75; }
int f76(void) { return 76; }
int f77(void) { return 77; }
int f78(void) { return 78; }
int f79(void) { return 79; }
int f80(void) { return 80; }
int f81(void) { return 81; }
int f82(void) { return 82; }
int f83(void) { return 83; }
int f84(void) { return 84; }
int f85(void) { return 85; }
int f86(void) { return 86; }
int f87(void) { return 87; }
int f88(void) { return 88; }
int f89(void) { return 89; }
int f90(void) { return 90; }
int f91(void) { return 91; }
int f92(void) { return 92; }
int f93(void) { return 93; }
int f94(void) { return 94; }
int f95(void) { return 95; }
int f96(void) { return 96; }
int f97(void) { return 97; }
int f98(void) { return 98; }
int f99(void) { return 99; }
"


-- A flexible array member initialised from a string (#214): the checker
-- compares its contents without sorting (`flexInitAgreesB`), as it does a
-- fixed array's; deciding `FlexInitAgrees` as stated sorts the writes, and
-- needs more than 5000 (thousand heartbeats).
frozen_c flexString := "struct s { int n; char d[]; };\nstruct s v = { 1, \"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\" };\n"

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

/-! ## Arrays across the freeze's chunks of 32

Every element, in order, of arrays of 1000 numbers and of 100 functions;
the bound on the kernel's work also fails a literal that the kernel
reduces in quadratic time (a tree of `Array.append`s, which took 30 times
as long here). -/

set_option maxHeartbeats 2000 in
example : range1000.toList = List.range 1000 := by decide +kernel

set_option maxHeartbeats 1000 in
example : many.functions.toList.map (·.name) =
    ["f0", "f1", "f2", "f3", "f4", "f5", "f6", "f7", "f8", "f9", "f10", "f11", "f12", "f13",
    "f14", "f15", "f16", "f17", "f18", "f19", "f20", "f21", "f22", "f23", "f24", "f25", "f26",
    "f27", "f28", "f29", "f30", "f31", "f32", "f33", "f34", "f35", "f36", "f37", "f38", "f39",
    "f40", "f41", "f42", "f43", "f44", "f45", "f46", "f47", "f48", "f49", "f50", "f51", "f52",
    "f53", "f54", "f55", "f56", "f57", "f58", "f59", "f60", "f61", "f62", "f63", "f64", "f65",
    "f66", "f67", "f68", "f69", "f70", "f71", "f72", "f73", "f74", "f75", "f76", "f77", "f78",
    "f79", "f80", "f81", "f82", "f83", "f84", "f85", "f86", "f87", "f88", "f89", "f90", "f91",
    "f92", "f93", "f94", "f95", "f96", "f97", "f98", "f99"] := by
  decide +kernel

/-! ## The checker -/

set_option maxHeartbeats 2000 in
theorem tiny_wellTyped : WellTyped .x86_64_linux tiny := wellTyped_of_isOk (by decide +kernel)

set_option maxHeartbeats 10000 in
theorem rich_wellTyped : WellTyped .x86_64_linux rich := wellTyped_of_isOk (by decide +kernel)

set_option maxHeartbeats 2000 in
theorem bits_wellTyped : WellTyped .x86_64_linux bits := wellTyped_of_isOk (by decide +kernel)

set_option maxHeartbeats 4000 in
theorem flexString_wellTyped : WellTyped .x86_64_linux flexString :=
  wellTyped_of_isOk (by decide +kernel)

/-! The compositional entry (`Check.wellTyped_of_parts`): the example of
docs/INTERFACE.md, *Proofs by reduction*, as it is there, for `P := rich`
(the second chunk of functions empty). -/

namespace PartsExample

abbrev P : Program := rich

open LeanCFrontend.Check

-- For a frozen program `P` of at most 64 objects and 128 functions:
theorem facts : checkProgramFacts .x86_64_linux P = true := by decide +kernel
theorem g0 : checkGlobalsFrom .x86_64_linux P 0 64 = true := by decide +kernel
theorem f0 : checkFunctionsFrom .x86_64_linux P 0 64 = true := by decide +kernel
theorem f1 : checkFunctionsFrom .x86_64_linux P 64 64 = true := by decide +kernel
theorem wt : WellTyped .x86_64_linux P :=
  wellTyped_of_parts facts
    (globalsFrom_step g0 (globalsFrom_done (by decide +kernel)))
    (functionsFrom_step f0 (functionsFrom_step f1 (functionsFrom_done (by decide +kernel))))
    (sharedGlobalsFrom_done (by decide +kernel)) (sharedFunctionsFrom_done (by decide +kernel))

/-- A part fails on the mutated program the checker rejects below. -/
example : checkFunctionsFrom .x86_64_linux { tiny with
    functions := tiny.functions.modify 0 fun f => { f with type := .mk f.type.ret [] false true } } 0 64 =
    false := by
  decide +kernel

end PartsExample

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
      match elaborateOpts {} tinySrc, elaborateOpts {} richSrc, elaborateOpts {} bitsSrc,
          elaborateOpts {} manySrc with
      | .ok t, .ok r, .ok b, .ok m =>
        if t == tiny && r == rich && b == bits && m == many && range1000 == Array.range 1000 then none
        else some "a literal differs from its value"
      | _, _, _, _ => some "elaboration failed" }

/-- The resident memory of this process, in KiB (Linux; `none` elsewhere). -/
def residentKiB : IO (Option Nat) := do
  let some status ← (some <$> IO.FS.readFile "/proc/self/status") <|> pure none | return none
  for line in status.splitOn "\n" do
    if line.startsWith "VmRSS:" then
      return some (String.ofList (line.toList.filter Char.isDigit)).toNat!
  return none

/-- The compiled checker's name tables are hash maps only (`KMap.empty`
is `KMap.emptyFast` there). Building a `KSet` of 500000 names takes the
memory of a `Std.HashSet` of them (26 MB measured, x86_64), not also that
of a deferred trie (a thunk per insertion holding the previous one, as at
6f9746b: 62 MB); and building it and looking up every name takes the time
of a hash set (140 ms), not of the kernel's tree of buckets
(without the `@[csimp]` on `KMap.empty`: 2.7 to 3.6 s). -/
def ksetMemory : TestCase :=
  { name := "a compiled KSet is a hash set only"
    run := do
      let n := 500000
      let names := (List.range n).map fun i => s!"name{i}"
      let ref ← IO.mkRef (KSet.empty)
      let some before ← residentKiB | return none
      let t0 ← IO.monoMsNow
      ref.set (KSet.ofList names)
      let some after ← residentKiB | return none
      let s ← ref.get
      if !names.all s.contains || s.contains "name" then return some "a lookup is wrong"
      let ms := (← IO.monoMsNow) - t0
      let mb := (after - before) / 1024
      return if mb ≤ 50 && ms ≤ 1000 then none
        else some s!"building the set took {mb} MB (limit 50 MB), and with the lookups {ms} ms (limit 1000 ms)" }

def suites : List (String × List TestCase) := [("kernel reduction (#253)", [literalsEvaluate])]

/-- Run first (`tests/LeanCFrontendTests/Main.lean`), before other tests
leave free memory that the set could reuse. -/
def memorySuites : List (String × List TestCase) := [("compiled name tables (#253)", [ksetMemory])]

/-- The kernel maps' hash of the empty name (a symbol of `__asm__("")`)
reads no byte, in the kernel and in the compiled code (#424). -/
example : LeanCFrontend.strHashK "" = 0 := by decide +kernel
#guard LeanCFrontend.strHashK "" = 0 && LeanCFrontend.strHashK "a" != 0

end LeanCFrontendTests.KernelTests
