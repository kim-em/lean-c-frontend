/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Harness
import LeanCFrontend

/-!
Unit tests for the requests from lean-verified-c-compiler:

* the `<math.h>` builtins with nodes of their own (#230:
  `Builtin.toIntegral`, `Builtin.copysign`, and `Builtin.fabs` of every
  real floating type): the names, elaboration, `__has_builtin`, and the
  interpreter's rounding (`FloatBits.roundIntegral`) in every format;
* `return e;` with a `void` `e` in a `void` function (#231): the two
  statements `e; return;` in the GNU dialects, rejected in the ISO ones.
-/

namespace LeanCFrontendTests.CompatTests

open LeanCFrontend LeanCFrontend.Ast

def env : Env := Env.x86_64LinuxGlibc #[]

def failsWith (name : String) (src id : String) (e : Env := env) : TestCase :=
  { name, run := pure <|
      match elaborate e src with
      | .ok _ => some s!"elaborated; expected [{id}]"
      | .error ds => if ds.any (·.id == id) then none else some s!"expected [{id}], got {ds.toList.map (·.id)}" }

def ok (name : String) (src : String) (test : Program → Bool := fun _ => true) (e : Env := env) :
    TestCase :=
  { name, run := pure <|
      match elaborate e src with
      | .ok r => if test r.program then none else some "the result is not as expected"
      | .error ds => some s!"diagnostics: {ds.toList.map (·.render)}" }

/-- The returned expressions of the function `fn`, by a shallow walk. -/
partial def returned (p : Program) (fn : String) : List Expr := Id.run do
  let some f := p.functions.find? (·.name == fn) | return []
  let some b := f.body | return []
  let rec go : Stmt → List Expr
    | .ret (some e) => [e]
    | .block _ ss => ss.toList.flatMap go
    | .label _ s => go s
    | _ => []
  return go b.body

/-- The node under conversions. -/
partial def strip (e : Expr) : Expr :=
  match e.node with
  | .conv _ x _ _ => strip x
  | _ => e

/-! ## #230: the `<math.h>` builtins -/

def isMath (b : Builtin) (k : FloatKind) (fe : Bool) (e : Expr) : Bool :=
  match (strip e).node, (strip e).ty.ty with
  | .builtin b' args _ fe', .float k' => b' == b && k' == k && fe' == fe && args.all (·.ty.ty == .float k)
  | _, _ => false

def bits64 (x : Nat) : FloatBits := .binary64 (BitVec.ofNat 64 x)
def bits32 (x : Nat) : FloatBits := .binary32 (BitVec.ofNat 32 x)

/-- `roundIntegral` of the `double` with bits `x` in mode `rm`: the result's
bits and whether it is inexact. -/
def ri64 (rm : IEEEFloat.RoundingMode) (x : Nat) : Nat × Bool :=
  let (r, i) := (bits64 x).roundIntegral false rm
  (r.toNat, i)

def mathBuiltins : List TestCase :=
  [checkEq "the names of the math builtins are those of their nodes"
     (Ast.mathBuiltins.map (·.defaultName)) (Ast.mathBuiltinNames.map ("__builtin_" ++ ·)),
   checkEq "a name with a suffix names the node and the type"
     ([ "__builtin_floorf", "__builtin_fabs", "__builtin_copysignl", "__builtin_rint", "__builtin_floorll",
        "__builtin_sqrtf", "floor" ].map Ast.mathBuiltin?)
     [some (.toIntegral .floor, .float), some (.fabs, .double), some (.copysign, .longDouble),
      some (.toIntegral .rint, .double), none, none, none],
   ok "each builtin is its node, of the type of its suffix"
     ("float a(float x) { return __builtin_floorf(x); }\n" ++
      "double b(double x) { return __builtin_ceil(x); }\n" ++
      "long double c(long double x) { return __builtin_truncl(x); }\n" ++
      "float d(float x) { return __builtin_roundf(x); }\n" ++
      "double e(double x) { return __builtin_rint(x); }\n" ++
      "float f(float x) { return __builtin_fabsf(x); }\n" ++
      "long double g(long double x, long double y) { return __builtin_copysignl(x, y); }\n")
     (fun p => (returned p "a").any (isMath (.toIntegral .floor) .float false) &&
       (returned p "b").any (isMath (.toIntegral .ceil) .double false) &&
       (returned p "c").any (isMath (.toIntegral .trunc) .longDouble false) &&
       (returned p "d").any (isMath (.toIntegral .round) .float false) &&
       (returned p "e").any (isMath (.toIntegral .rint) .double false) &&
       (returned p "f").any (isMath .fabs .float false) &&
       (returned p "g").any (isMath .copysign .longDouble false)),
   ok "the arguments convert to the type"
     "double a(int i) { return __builtin_floor(i); }\nfloat b(double x, int s) { return __builtin_copysignf(x, s); }"
     (fun p => (returned p "a").any (isMath (.toIntegral .floor) .double false) &&
       (returned p "b").any (isMath .copysign .float false)),
   ok "in the scope of FENV_ACCESS ON the roundings have the flag, copysign not"
     ("#pragma STDC FENV_ACCESS ON\ndouble a(double x) { return __builtin_rint(x); }\n" ++
      "float b(float x) { return __builtin_floorf(x); }\ndouble c(double x) { return __builtin_copysign(x, x); }\n")
     (fun p => (returned p "a").any (isMath (.toIntegral .rint) .double true) &&
       (returned p "b").any (isMath (.toIntegral .floor) .float true) &&
       (returned p "c").any (isMath .copysign .double false)),
   failsWith "copysign takes two arguments" "double a(double x) { return __builtin_copysign(x); }"
     "expr.builtin-args",
   failsWith "floor takes one" "double a(double x) { return __builtin_floor(x, x); }" "expr.builtin-args",
   failsWith "not a constant expression" "static double d = __builtin_floor(2.5);" "init.not-constant",
   failsWith "the l forms under --reject=long-double"
     "long double a(long double x) { return __builtin_floorl(x); }" "profile.long-double"
     { env with profile := Profile.ofList [.longDouble] },
   check "__has_builtin is 1 for every form on x86-64"
     ((["floor", "ceilf", "truncl", "roundf", "rintl", "copysign", "copysignf", "fabsf", "fabsl"].map
        fun n => InternalCpp.hasBuiltin Target.x86_64_linux s!"__builtin_{n}") == List.replicate 9 1),
   check "the features header defines the l forms with the long double constants"
     (let parts := Headers.features.splitOn "#if __LDBL_MANT_DIG__"
      parts.length == 2 && (parts[1]!.splitOn "__lean_cfront_has_builtin___builtin_floorl 1").length > 1 &&
        (parts[0]!.splitOn "__lean_cfront_has_builtin___builtin_floorf 1").length > 1),
   -- 2.5, -2.5, -0.5, 0.5 + 2^-53 (0.5000000000000001), 2^52 + 0.5 is not a
   -- double (2^52 has ulp 1), 4503599627370495.5, +inf, a signalling NaN.
   checkEq "floor, ceil, trunc and round of 2.5"
     ([.down, .up, .towardZero, .nearestAway, .nearestEven].map (ri64 · 0x4004000000000000))
     [(0x4000000000000000, true), (0x4008000000000000, true), (0x4000000000000000, true),
      (0x4008000000000000, true), (0x4000000000000000, true)],
   checkEq "of -2.5" ([.down, .up, .towardZero, .nearestAway, .nearestEven].map (ri64 · 0xc004000000000000))
     [(0xc008000000000000, true), (0xc000000000000000, true), (0xc000000000000000, true),
      (0xc008000000000000, true), (0xc000000000000000, true)],
   checkEq "ceil and trunc of -0.5 are -0, floor -1"
     ([.up, .towardZero, .down, .nearestEven].map (ri64 · 0xbfe0000000000000))
     [(0x8000000000000000, true), (0x8000000000000000, true), (0xbff0000000000000, true),
      (0x8000000000000000, true)],
   checkEq "round of the double below 0.5 is 0" (ri64 .nearestAway 0x3fdfffffffffffff) (0, true),
   checkEq "4503599627370495.5 rounds to even, and away"
     ([.nearestEven, .nearestAway].map (ri64 · 0x432fffffffffffff))
     [(0x4330000000000000, true), (0x4330000000000000, true)],
   checkEq "an integral value, -0 and infinity are unchanged"
     ([0x4330000000000001, 0x8000000000000000, 0x7ff0000000000000].map (ri64 .down))
     [(0x4330000000000001, false), (0x8000000000000000, false), (0x7ff0000000000000, false)],
   checkEq "a signalling NaN is quietened" (ri64 .down 0x7ff0000000000001) (0x7ff8000000000001, false),
   checkEq "float: floor of -1.5 and ceil of 1.25"
     ([((bits32 0xbfc00000).roundIntegral false .down).1.toNat,
       ((bits32 0x3fa00000).roundIntegral false .up).1.toNat])
     [0xc0000000, 0x40000000],
   checkEq "x87 extended: floor of -2.5 is -3"
     (((FloatBits.x87Extended (BitVec.ofNat 80 0xc000a000000000000000)).roundIntegral false .down).1.toNat)
     0xc000c000000000000000,
   checkEq "binary128: trunc of 2.75 is 2"
     (((FloatBits.binary128 (BitVec.ofNat 128 0x40006000000000000000000000000000)).roundIntegral true
        .towardZero).1.toNat)
     0x40000000000000000000000000000000]

/-! ## #231: `return` of a void expression -/

def iso : Env := { env with dialect := ⟨.c17, false⟩ }

/-- The body of `fn` is `{ block [] [expr (call), ret none] }`. -/
def returnsVoidCall (p : Program) (fn : String) : Bool := Id.run do
  let some f := p.functions.find? (·.name == fn) | return false
  let some b := f.body | return false
  let .block _ ss := b.body | return false
  match ss.toList with
  | [Stmt.block ls inner] =>
    match ls.toList, inner.toList with
    | [], [Stmt.expr e, Stmt.ret none] => return (e.node matches .call ..)
    | _, _ => return false
  | _ => return false

def returnVoid : List TestCase :=
  [ok "gnu17: return of a void call is the call, then return"
     "void g(void);
void f(void) { return g(); }" (fun p => returnsVoidCall p "f"),
   ok "gnu17: a cast to void" "void f(int x) { return (void)x; }",
   ok "gnu17: through a VLA's scope" "void g(int);
void f(int n) { int a[n]; a[0] = 0; return g(a[0]); }",
   failsWith "c17: rejected, as by -pedantic-errors" "void g(void);
void f(void) { return g(); }"
     "stmt.return-value" iso,
   ok "c17: accepted under __extension__"
     "void g(void);
void f(void) { __extension__ ({ return g(); }); }" (e := iso),
   failsWith "gnu17: a value of another type is still an error" "int g(void);
void f(void) { return g(); }"
     "stmt.return-value",
   failsWith "gnu17: a void expression in a non-void function is an error"
     "void g(void);
int f(void) { return g(); }" "conv.incompatible"]

def suites : List (String × List TestCase) :=
  [("lean-verified-c-compiler requests", mathBuiltins ++ returnVoid)]

end LeanCFrontendTests.CompatTests
