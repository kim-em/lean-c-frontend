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
  statements `e; return;` in the GNU dialects, rejected in the ISO ones;
* GNU static initialisers of flexible array members (#214): the count,
  the extent, the dialect and storage rules, and the checker's rule
  (`FlexInitAgrees`), which rejects initialisers whose forms disagree;
* the truth and comparisons of pointer constants in static initialisers
  (#332, #333), and integer folds of pointer values (#334): their folded
  values, the forms refused and the overflows flagged.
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
  | .conv _ x _ _ _ => strip x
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

/-! ## #214: static initialisers of flexible array members -/

def flexSrc : String :=
  "struct s { long n; char d[]; };\nstruct s v = { 2, \"hello\" };\n" ++
  "struct t { int n; unsigned char b[]; };\nstatic const struct t w = { 3, { 1, 2, 3 } };\n" ++
  "const void *use = &w;\n"

def program (src : String) (e : Env := env) : Option Program :=
  match elaborate e src with
  | .ok r => some r.program
  | .error _ => none

/-- The global `n`'s initialiser. -/
def initOf (p : Program) (n : String) : Option GlobalInit :=
  (p.globals.find? (·.name == n)).bind (·.init)

def flatBytes (gi : GlobalInit) : Nat :=
  gi.flat.foldl (fun n it => n + match it with
    | .zeros k => k | .int w _ => w | .float32 _ => 4 | .float64 _ => 8 | .addr .. => 8 | _ => 16) 0

/-- `p` with the initialiser of global `n` changed by `f`. -/
def mutate (p : Program) (n : String) (f : GlobalInit → GlobalInit) : Program :=
  { p with globals := p.globals.map fun g => if g.name == n then { g with init := g.init.map f } else g }

def checks (p : Program) : Bool := (Check.checkWellTyped Target.x86_64_linux p).isOk

/-- `test` of the program `src` elaborates to; false when it does not. -/
def withProgram (src : String) (test : Program → Bool) : Bool :=
  match program src with
  | some p => test p
  | none => false

/-- One flexible array element of `2 ^ 62` bytes: an extent of `4 + 2 ^ 62`;
two would exceed the largest object size (`2 ^ 63 - 1`). -/
def bigSrc : String := "struct s { int n; char d[][1L << 62]; } v = { 1, { {} } };"
def bigSrc2 : String := "struct s { int n; char d[][1L << 62]; } v = { 1, { {}, {} } };"

/-- The program of `bigSrc` with two elements: typed, flattened and counted
consistently, past the largest object size. -/
def bigMutation (p : Program) : Program :=
  mutate p "v" fun gi =>
    { gi with flexCount := 2,
              typed := match gi.typed with
                | .struct ms => .struct (ms.set! (ms.size - 1) (.array #[.zero, .zero]))
                | x => x,
              flat := #[.int 4 1, .zeros (2 * 2 ^ 62)] }

def flexInit : List TestCase :=
  [checkEq "a string literal: 6 elements, extent 8 + 6"
     ((program flexSrc).bind fun p => (initOf p "v").map fun gi => (gi.flexCount, flatBytes gi))
     (some (6, 14)),
   checkEq "a byte array: 3 elements, extent 4 + 3"
     ((program flexSrc).bind fun p => (initOf p "w").map fun gi => (gi.flexCount, flatBytes gi))
     (some (3, 7)),
   checkEq "no element: flexCount 0, extent sizeof"
     ((program "struct s { long n; char d[]; } v = { 2 };").bind fun p =>
        (initOf p "v").map fun gi => (gi.flexCount, flatBytes gi))
     (some (0, 8)),
   checkEq "designated elements count to the last"
     ((program "struct s { int n; int d[]; } v = { .d = { [4] = 1, [1] = 2 } };").bind fun p =>
        (initOf p "v").map fun gi => (gi.flexCount, flatBytes gi))
     (some (5, 24)),
   failsWith "c17: rejected, as by -pedantic-errors" "struct s { int n; char d[]; } v = { 1, \"a\" };"
     "init.flexible-member" iso,
   ok "c17: accepted under __extension__"
     "__extension__ struct s { int n; char d[]; } v = { 1, \"a\" };" (e := iso),
   failsWith "an automatic object" "struct s { int n; char d[]; };\nvoid f(void) { struct s v = { 1, \"a\" }; }"
     "init.flexible-nonstatic",
   failsWith "a member of a member" "struct s { int n; char d[]; };\nstruct u { int x; struct s s; } v = { 1, { 2, \"a\" } };"
     "unsupported.flexible-init",
   failsWith "a compound literal at file scope" "struct s { int n; char d[]; };\nstruct s *p = &(struct s){ 1, \"a\" };"
     "unsupported.flexible-init",
   -- Each checker test needs its fixture: a program that does not
   -- elaborate fails it.
   check "the checker accepts the elaborated program" (withProgram flexSrc checks),
   check "the checker rejects a count that is not the typed form's"
     (withProgram flexSrc fun p => !checks (mutate p "v" fun gi => { gi with flexCount := 5 })),
   -- The final run of zeros (the terminator) one byte longer: the extent
   -- changes and the contents and canonical form do not.
   check "the checker rejects flattened data that does not cover the extent"
     (withProgram flexSrc fun p =>
       (initOf p "v").any (fun gi => gi.flat.back? matches some (.zeros _)) &&
       !checks (mutate p "v" fun gi => { gi with flat := gi.flat.modify (gi.flat.size - 1) fun
         | .zeros k => .zeros (k + 1) | it => it })),
   check "the checker rejects the elements without the count"
     (withProgram flexSrc fun p => !checks (mutate p "v" fun gi => { gi with flexCount := 0 })),
   check "the checker rejects a count on an object without a flexible array member"
     (withProgram "int x = 1;" fun p => !checks (mutate p "x" fun gi => { gi with flexCount := 1 })),
   failsWith "an extent past the largest object size" bigSrc2 "decl.array-too-large",
   check "the checker accepts one element of 2^62 bytes" (withProgram bigSrc checks),
   check "the checker rejects an extent past the largest object size"
     (withProgram bigSrc fun p => !checks (bigMutation p)),
   check "the decoder rejects an extent past the largest object size"
     (withProgram bigSrc fun p =>
       match JsonCodec.decodeString (JsonCodec.encodeString (bigMutation p)) with
       | .error e => e.msg.startsWith "the object's extent"
       | .ok _ => false),
   check "the decoder rejects a count past the largest object size"
     (withProgram bigSrc fun p =>
       match JsonCodec.decodeString (JsonCodec.encodeString
           (mutate p "v" fun gi => { gi with flexCount := 2 ^ 63 })) with
       | .error e => e.msg.startsWith "flexCount exceeds"
       | .ok _ => false)]

/-- The integer constant the scalar initialiser of global `n` is folded to. -/
def intInit (p : Program) (n : String) : Option Int :=
  match (initOf p n).map (·.typed) with
  | some (StaticInit.scalar e) => match e.node with
    | .intConst v => some v
    | _ => none
  | _ => none

/-- The integer constant the first member of the structure global `n` is
folded to. -/
def firstMemberInit (p : Program) (n : String) : Option Int :=
  match (initOf p n).map (·.typed) with
  | some (StaticInit.struct ms) => match ms[0]? with
    | some (StaticInit.scalar e) => match e.node with
      | .intConst v => some v
      | _ => none
    | _ => none
  | _ => none

/-- The values `src` folds the globals `ns` to, when it elaborates and the
checker accepts it. -/
def folded (src : String) (ns : List String) : Option (List Int) :=
  (program src).bind fun p => if checks p then ns.mapM (intInit p) else none

def ptrDecls : String :=
  "int g, h, a[2]; struct S { int m, n; } s; int f(void) { return 0; }\n" ++
  "extern int w __attribute__((weak)), w2 __attribute__((weak)); int wd __attribute__((weak)) = 1;\n"

/-- The truth and comparisons of pointer constants in static initialisers
(#332, #333): one rule (`Elab.ptrTruthE`, `Elab.ptrCompare`) wherever they
appear, folded where the frontend knows the value, as GCC folds it, and
otherwise `init.not-constant`. -/
def pointerTruth : List TestCase :=
  let no (name src : String) := failsWith name (ptrDecls ++ src) "init.not-constant"
  [checkEq "an address against null, nested, as GCC folds it"
     (folded (ptrDecls ++ "int x1 = &g == 0, x2 = 0 != &g, x3 = (char *)&s.n == 0, x4 = (int)(&g != 0) + 3, " ++
        "x5 = f == 0, x6 = &wd != 0, x7 = (1 ? &g : 0) == 0, x8 = \"abc\" != 0;")
       ["x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8"])
     (some [0, 1, 0, 4, 0, 1, 0, 1]),
   checkEq "integer-valued pointers compare as values"
     (folded (ptrDecls ++ "int x1 = (int *)0 == 0, x2 = (int *)4 == (int *)4, x3 = (int *)4 != (int *)8;")
       ["x1", "x2", "x3"])
     (some [1, 1, 1]),
   checkEq "two addresses in one object compare as their offsets, just past its end included"
     (folded (ptrDecls ++ "int x1 = &a[0] < &a[1], x2 = &a[1] == a + 1, x3 = a + 2 > a, " ++
        "x4 = &s.n + 1 == (int *)(&s + 1), x5 = &g + 1 > &g, x6 = &w == &w, x7 = &w < &w + 1;")
       ["x1", "x2", "x3", "x4", "x5", "x6", "x7"])
     (some [1, 1, 1, 1, 1, 1, 1]),
   checkEq "two objects at the same offset are unequal"
     (folded (ptrDecls ++ "int x1 = &g == &h, x2 = &g + 1 != &h + 1, x3 = (void *)&g == (void *)f, " ++
        "x4 = &w == &g, x5 = \"ab\" == \"abc\";")
       ["x1", "x2", "x3", "x4", "x5"])
     (some [0, 1, 0, 0, 0]),
   checkEq "truth: !, &&, ||, ?: and (_Bool), nested"
     (folded (ptrDecls ++ "int x1 = !&g, x2 = !(a + 2), x3 = &g && 1, x4 = 0 || a, x5 = &g ? 5 : 6, " ++
        "x6 = (_Bool)(a + 2) + 1, x7 = !(int *)0, x8 = (_Bool)(int *)4;")
       ["x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8"])
     (some [0, 0, 1, 1, 5, 2, 1, 1]),
   checkEq "an object's extent counts its flexible array member's elements"
     (folded "struct F { int n; int d[]; } fl = { 1, { 2, 3 } }; int x = (_Bool)(fl.d + 2), y = &fl.d[2] > fl.d;"
       ["x", "y"])
     (some [1, 1]),
   check "a _Bool object keeps its (_Bool) pointer operand (#68), checked"
     ((program (ptrDecls ++ "_Bool b = (_Bool)(a + 2);")).any fun p => checks p &&
       (match (initOf p "b").map (·.typed) with
        | some (StaticInit.scalar e) => (e.node matches .conv .toBool ..)
        | _ => false)),
   -- #333: an address outside its object, whose truth C does not define.
   no "#333: (_Bool)(a - 1) in an int" "int x = (_Bool)(a - 1);",
   no "#333: nested in arithmetic" "int x = (_Bool)(a - 1) + 1;",
   no "#333: in a member" "struct { int m; } t = { (_Bool)(a - 1) };",
   no "#333: in an element" "int y[2] = { 0, (_Bool)(a + 3) };",
   no "#333: in an int bit-field" "struct { int b : 2; } t = { (_Bool)(a - 1) };",
   check "#68: a _Bool bit-field's own conversion keeps its operand"
     ((program (ptrDecls ++ "struct { _Bool b : 1; } t = { (_Bool)(a - 1) };")).any checks),
   no "#333: in a block-scope static" "int k(void) { static int y = !(a - 1); return y; }",
   -- A `_Bool` object's own conversion keeps its pointer (#68), whose
   -- arithmetic is the consumer's to check.
   check "#68: a _Bool object's own (_Bool)(a - 1) keeps its operand"
     ((program (ptrDecls ++ "_Bool b = (_Bool)(a - 1), c = (int *)0 + 1;")).any fun p => checks p &&
       ["b", "c"].all fun n => (match (initOf p n).map (·.typed) with
        | some (StaticInit.scalar e) => (e.node matches .conv .toBool ..)
        | _ => false)),
   no "#68: a _Bool object's own conversion of a weak symbol" "_Bool b = (_Bool)&w;",
   no "#333: the condition of a pointer" "int *p = (a - 1) ? &g : 0;",
   no "#333: a function plus an offset" "int x = (_Bool)(f + 1);",
   no "#333: past the start of an incomplete array" "extern int e[]; int x = (_Bool)(e + 1);",
   no "an address outside its object, against null" "int x = a - 1 == 0;",
   no "an address outside its object, ordered" "int x = a + 3 > a;",
   no "a difference outside its object" "int x = &a[3] - a;",
   no "past a flexible array member's elements" "struct F { int n; int d[]; } fl = { 1, { 2 } }; int x = (_Bool)(fl.d + 2);",
   no "an integer from addresses outside their object" "long x = (long)(a - 1) - (long)a;",
   -- #332: comparisons whose value is not known.
   no "an undefined weak symbol against null" "int x = &w == 0;",
   no "the truth of an undefined weak symbol" "int x = !&w;",
   no "two undefined weak symbols" "int x = &w == &w2;",
   no "two objects, ordered" "int x = &g < &h;",
   no "an address and null, ordered" "int x = &g > (int *)0;",
   no "two objects at different offsets" "int x = &g + 1 == &h;",
   no "an object and a member at another offset" "int x = (void *)&g != (void *)&s.n;",
   no "an alias and its target" "extern int al __attribute__((alias(\"g\"))); int x = &al == &g;",
   no "two string literals that may share storage" "int x = \"a\" == \"a\";",
   no "an address and an integer value" "int x = &g == (int *)4;",
   no "a thread-local object" "_Thread_local int t; int x = &t == 0;"]

/-- Whether `src` elaborates with the warning `id`, to a program the
checker accepts. -/
def warnsWith (src id : String) : Bool :=
  match elaborate env src with
  | .ok r => checks r.program && r.diagnostics.any (·.id == id)
  | .error _ => false

/-- Integer folds of pointer values (#334): the pointer arithmetic on the
path of a pointer constant is checked (C11 6.5.6p8, `Elab.ptrEval`), and
an overflow of an integer on it is flagged (`const.overflow`), as in
arithmetic. -/
def pointerArith : List TestCase :=
  let no (name src : String) := failsWith name src "init.not-constant"
  [no "#334: (int)((char *)0 + 5)" "int x = (int)((char *)0 + 5);",
   no "#334: a condition outside its object" "int a[2]; int x = (int)((a - 1) ? (void *)1 : (void *)0);",
   no "arithmetic on a null pointer, compared" "int x = (char *)0 + 5 == 0;",
   no "arithmetic on an integer-valued pointer, truth" "int x = (_Bool)((int *)4 + 1);",
   no "a step outside its object, back inside" "int a[4]; int x = a + 5 - 4 != 0;",
   no "an element past the end, its address" "int a[4]; int x = (_Bool)&(&a[5])[-2];",
   check "#334: the overflow in (int)(void *)(I + 1) is flagged"
     (warnsWith "enum { I = 2147483647 }; int x = (int)(void *)(I + 1);" "const.overflow"),
   check "an overflow on a pointer's path is flagged in its truth"
     (warnsWith "enum { I = 2147483647 }; int x = (void *)(I + 1) != 0;" "const.overflow"),
   check "an overflow on a pointer initialiser's path is flagged"
     (warnsWith "enum { I = 2147483647 }; int *p = (void *)(I + 1);" "const.overflow"),
   checkEq "adding nothing to a null pointer, and the end of an array"
     (folded "int a[4]; int x = (int)((char *)0 + 0), y = (_Bool)&a[4], z = (int)(void *)5;" ["x", "y", "z"])
     (some [0, 1, 5])]

/-- The review of #332 to #334: one evaluation of a pointer constant
(`Elab.ptrEval`) gives its value, the first operation on its path C does
not define, and whether an integer on it overflowed, tracking the array
(and aggregate) each step points into; every fold of a pointer value
consumes it. One case for each finding. -/
def pointerPaths : List TestCase :=
  let no (name src : String) := failsWith name src "init.not-constant"
  let ok (src : String) : Bool := (program src).any checks
  [-- A step is checked against its own array: a row, or a member.
   no "a step past the end of a row" "int a[2][2]; int x = a[0] + 3 != 0;",
   no "a step past the end of a row, its truth" "int a[2][2]; int x = (_Bool)(a[0] + 3);",
   no "a step past the end of an array member" "struct T { int p[2]; int q; } t; int x = t.p + 3 != 0;",
   no "an element of a row past the end" "int a[2][2]; int x = &a[2][0] != 0;",
   checkEq "steps in their rows, and bytes of the whole object"
     (folded "int a[2][2]; struct T { int p[2]; int q; } t; int x = a[0] + 2 != 0, y = (char *)t.p + 12 != 0;"
       ["x", "y"])
     (some [1, 1]),
   -- Ordered comparisons need a common array or aggregate (6.5.8p5).
   no "two rows, ordered" "int a[2][2]; int x = a[0] < a[1];",
   no "elements of two rows, ordered" "int a[2][2]; int x = &a[0][1] < &a[1][0];",
   checkEq "ordered in one row, one array of rows, one structure, or as bytes"
     (folded ("int a[2][2]; struct S { int m, n; } s; int x1 = a[0] + 1 < a[0] + 2, x2 = &a[0] < &a[1], " ++
        "x3 = (char *)a[0] < (char *)a[1], x4 = a[0] == a[1], x5 = &s.m < &s.n;")
       ["x1", "x2", "x3", "x4", "x5"])
     (some [1, 1, 1, 0, 1]),
   -- An integer round trip carries the path of the pointer it came from.
   no "a round trip through an address outside its array"
     "int a[2]; int x = (int *)((long)(a + 3) - sizeof(int)) == a + 2;",
   checkEq "a round trip to the address converted"
     (folded "int a[2]; int x = (int *)(long)a == a, y = (int *)(long)(a + 1) != 0, z = (int *)((long)a + 4 - 4) == a;"
       ["x", "y", "z"])
     (some [1, 1, 1]),
   -- At an offset, it is not an address constant (6.6p9), as GCC refuses
   -- it in a fold; a pointer object keeps it, as GCC does.
   no "a round trip at an offset, compared" "int a[2]; int x = (int *)((long)a + 4) == a + 1;",
   no "a round trip at an offset, ordered" "int a[2]; int x = (int *)((long)a + 4) > a;",
   no "a round trip at an offset, its truth" "int a[2]; int x = (int *)((long)a + 4) ? 1 : 2;",
   no "a round trip at an offset, a _Bool's own conversion" "int a[2]; _Bool b = (_Bool)(int *)((long)(a + 1) + 4);",
   no "a round trip at an offset, a _Bool's implicit conversion" "int a[2]; _Bool b = (int *)((long)a + 4);",
   check "a round trip at an offset, in a pointer object"
     (ok "int a[2]; int *p = (int *)((long)a + 4), *q = (int *)((long)a + 4) + 1;"),
   -- Pointer-width integers compare, and are true, only from paths C defines.
   no "integers from an invalid path, compared" "int a[2]; int x = (long)(a + 3 - 2) == (long)(a + 1);",
   no "an integer from an invalid path, its truth" "int a[2]; int x = (long)(a + 3) != 0;",
   no "an integer from an invalid path, against 0" "int a[2]; int x = (long)(a + 3) == 0;",
   checkEq "integers from valid paths, compared"
     (folded "int a[2]; int x = (long)(a + 2 - 1) == (long)(a + 1);" ["x"]) (some [1]),
   -- Cancelling address terms keeps the paths of both operands.
   no "cancelled, the invalid pointer on the right" "int a[2]; long x = (long)a - (long)(a + 3);",
   no "cancelled, the invalid pointer on the left" "int a[2]; long x = (long)(a + 3) - (long)a;",
   checkEq "cancelled, both valid" (folded "int a[2]; long x = (long)(a + 2) - (long)a;" ["x"]) (some [8]),
   -- An object's own initialiser sees its flexible array member's elements.
   checkEq "a flexible array member in its own object's initialiser"
     ((program ("struct F { int n; int d[]; }; struct F f = { (_Bool)(f.d + 2), { 2, 3 } }; " ++
        "struct F f2 = { (f2.d + 2) != 0, { 2, 3 } }; struct F f3 = { (char *)&f3 + 12 != 0, { 2, 3 } };")).bind
       fun p => if checks p then ["f", "f2", "f3"].mapM (firstMemberInit p) else none)
     (some [1, 1, 1]),
   no "past a flexible array member's elements, in its own initialiser"
     "struct F { int n; int d[]; }; struct F f = { (f.d + 3) != 0, { 2, 3 } };",
   -- A bit-field that replaces the pointer by its value checks its path.
   no "an integer bit-field from arithmetic on a null pointer"
     "struct { unsigned long b : 3; } s = { (unsigned long)((char *)0 + 5) };",
   check "an integer bit-field from an integer-valued pointer"
     (ok "struct { unsigned long b : 3; } s = { (unsigned long)(void *)5 };"),
   -- An overflow is flagged wherever it is on the path.
   check "an overflow in the arithmetic condition of a pointer conditional"
     (warnsWith "enum { I = 2147483647 }; int g; int x = (((void *)(I + 1) != 0) ? &g : 0) != 0;" "const.overflow"),
   check "an overflow in an integer from a pointer"
     (warnsWith "enum { I = 2147483647 }; int x = (long)(void *)(I + 1) != 0;" "const.overflow"),
   check "an overflow in an index, in a difference of pointers"
     (warnsWith "enum { I = 2147483647 }; int a[2]; long x = (a + (I + I + 2)) - a;" "const.overflow"),
   check "an overflow in an index, in a difference of integers"
     (warnsWith "enum { I = 2147483647 }; int a[2]; long x = (long)(a + (I + I + 2)) - (long)a;" "const.overflow"),
   -- A complex conditional's condition is a pointer's truth too.
   check "a pointer condition of a complex conditional"
     (ok "int g; double _Complex x = &g ? 1.0 + 2.0i : 3.0 + 4.0i;"),
   no "an invalid pointer condition of a complex conditional"
     "int a[2]; double _Complex x = (a - 1) ? 1.0 + 2.0i : 3.0 + 4.0i;",
   -- Each condition is evaluated once: 200 levels took exponential time.
   check "pointer conditionals nested in their conditions"
     (let e := (List.range 200).foldl (fun e _ => s!"({e} ? &g : 0)") "&g"
      (folded s!"int g; int x = {e} != 0;" ["x"]) == some [1])]

def suites : List (String × List TestCase) :=
  [("lean-verified-c-compiler requests",
    mathBuiltins ++ returnVoid ++ flexInit ++ pointerTruth ++ pointerArith ++ pointerPaths)]

end LeanCFrontendTests.CompatTests
