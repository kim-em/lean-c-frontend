/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Harness
import LeanCFrontend

/-!
Unit tests for Clang's elementwise minimum and maximum builtins (#195;
`Ast.Builtin.elementwise`), accepted with `Env.elementwiseBuiltins`:

* the option, in the environment and its JSON form, and `__has_builtin` in
  the built-in preprocessor and in the external one's features header;
* elaboration (the node, its operands and type) and its diagnostics, and
  the checker's rule;
* the IEEE 754-2019 results and exceptions the interpreter computes
  (`Float.Fenv.minMax`), signed zeros and NaNs, on both targets;
* the JSON encoding, and `--emit=c`: the helpers, the textual fixed point
  and the normalised round trip (`Emit.Normal.decls`), with the option on
  and off when the output is elaborated again.

`tests/elementwise/run.sh` runs programs that use them against the Clang
of the Lean toolchain, the interpreter and GCC.
-/

namespace LeanCFrontendTests.ElementwiseTests

open LeanCFrontend LeanCFrontend.Ast

def envOn : Env := { Env.x86_64LinuxGlibc #[] with elementwiseBuiltins := true }
def envOff : Env := Env.x86_64LinuxGlibc #[]

def has (s frag : String) : Bool := (s.splitOn frag).length > 1

def ids (r : Except (Array Diagnostic) Elaborated) : List String :=
  match r with
  | .ok e => e.diagnostics.toList.map (·.id)
  | .error ds => ds.toList.map (·.id)

def failsWith (name : String) (env : Env) (src id : String) : TestCase :=
  { name, run := pure <|
      match elaborate env src with
      | .ok _ => some s!"elaborated; expected [{id}]"
      | .error ds => if ds.any (·.id == id) then none else some s!"expected [{id}], got {ds.toList.map (·.id)}" }

def ok (name : String) (env : Env) (src : String) (test : Program → Bool := fun _ => true) : TestCase :=
  { name, run := pure <|
      match elaborate env src with
      | .ok e => if test e.program then none else some "the result is not as expected"
      | .error ds => some s!"diagnostics: {ds.toList.map (·.render)}" }

/-- The builtin nodes of a function's return statements, by a shallow walk
of the body (enough for the bodies below). -/
partial def returned (p : Program) (fn : String) : List Expr := Id.run do
  let some f := p.functions.find? (·.name == fn) | return []
  let some b := f.body | return []
  let rec go : Stmt → List Expr
    | .ret (some e) => [e]
    | .block _ ss => ss.toList.flatMap go
    | .label _ s => go s
    | _ => []
  return go b.body

/-- The node of a returned expression, under conversions. -/
partial def strip (e : Expr) : Expr :=
  match e.node with
  | .conv _ x _ _ _ => strip x
  | _ => e

def isNode (op : MinMaxOp) (k : FloatKind) (fe : Bool) (e : Expr) : Bool :=
  match (strip e).node, (strip e).ty.ty with
  | .builtin (.elementwise op') args n fe', .float k' =>
    op' == op && k' == k && fe' == fe && n == op.builtinName && args.size == 2 &&
      args.all (·.ty.ty == .float k)
  | _, _ => false

def elaboration : List TestCase :=
  [ok "each builtin on double and float is its node" envOn
     ("double a(double x, double y) { return __builtin_elementwise_minimum(x, y); }\n" ++
      "double b(double x, double y) { return __builtin_elementwise_maximum(x, y); }\n" ++
      "float c(float x, float y) { return __builtin_elementwise_minimumnum(x, y); }\n" ++
      "float d(const float x, volatile float y) { return __builtin_elementwise_maximumnum(x, y); }\n")
     (fun p => (returned p "a").any (isNode .minimum .double false) &&
       (returned p "b").any (isNode .maximum .double false) &&
       (returned p "c").any (isNode .minimumNumber .float false) &&
       (returned p "d").any (isNode .maximumNumber .float false)),
   ok "in the scope of FENV_ACCESS ON the node has the flag" envOn
     "#pragma STDC FENV_ACCESS ON\ndouble a(double x, double y) { return __builtin_elementwise_minimum(x, y); }\n"
     (fun p => (returned p "a").any (isNode .minimum .double true)),
   ok "a float operand is not promoted; the result in a variadic call is" envOn
     "int printf(const char *, ...);\nvoid f(float x) { printf(\"%g\", __builtin_elementwise_minimum(x, 1.0f)); }\n",
   failsWith "without the option the builtins are unknown" envOff
     "double a(double x, double y) { return __builtin_elementwise_minimum(x, y); }" "unsupported.builtin",
   failsWith "without the option, minimumnum too" envOff
     "float a(float x, float y) { return __builtin_elementwise_maximumnum(x, y); }" "unsupported.builtin",
   ok "without the option a declared function of the name is a function" envOff
     "double __builtin_elementwise_minimum(double, double);\ndouble a(double x) { return __builtin_elementwise_minimum(x, x); }",
   failsWith "one operand" envOn "double a(double x) { return __builtin_elementwise_minimum(x); }"
     "expr.builtin-args",
   failsWith "three operands" envOn "double a(double x) { return __builtin_elementwise_maximum(x, x, x); }"
     "expr.builtin-args",
   failsWith "integer operands" envOn "int a(int x) { return __builtin_elementwise_minimum(x, x); }" "expr.type",
   failsWith "a float and a double" envOn
     "double a(float x, double y) { return __builtin_elementwise_minimum(x, y); }" "expr.type",
   failsWith "a double and an integer" envOn
     "double a(double x) { return __builtin_elementwise_minimumnum(x, 1); }" "expr.type",
   failsWith "long double operands are not supported" envOn
     "long double a(long double x) { return __builtin_elementwise_maximum(x, x); }" "unsupported.builtin",
   failsWith "not a constant expression (as for Clang)" envOn
     "static double d = __builtin_elementwise_minimum(1.0, 2.0);" "init.not-constant"]

/-- The text of the built-in preprocessor's output of `src` in `env`. -/
def cpp (env : Env) (src : String) : String := (InternalCpp.runPure env "t.c" src.toUTF8).text

/-- `A`, then for each builtin `1` or `0` as `__has_builtin` answers in
`#if`, then `Z`. -/
def queries : String :=
  "A\n" ++ String.join (["minimum", "maximum", "minimumnum", "maximumnum"].map fun n =>
    s!"#if __has_builtin(__builtin_elementwise_{n})\n1\n#else\n0\n#endif\n") ++ "Z\n"

/-- The output's tokens, without line markers and blank lines. -/
def tokens (s : String) : String :=
  " ".intercalate ((s.splitOn "\n").filter fun l => !l.trimAscii.isEmpty && !l.startsWith "#")

def preprocessing : List TestCase :=
  [check "the built-in preprocessor: __has_builtin is 1 with the option"
     (has (tokens (cpp envOn queries)) "A 1 1 1 1 Z"),
   check "the built-in preprocessor: __has_builtin is 0 without it"
     (has (tokens (cpp envOff queries)) "A 0 0 0 0 Z"),
   check "__has_builtin(__builtin_elementwise_min) is 0 (not one of them)"
     (has (tokens (cpp envOn "A\n#if __has_builtin(__builtin_elementwise_min)\n1\n#else\n0\n#endif\nZ\n")) "A 0 Z"),
   check "the features header defines them only after the option's macro"
     (let t := Headers.features
      let parts := t.splitOn ("#ifdef " ++ Headers.elementwiseBuiltinsMacro)
      parts.length == 2 &&
        (parts[1]!.splitOn "#define __lean_cfront_has_builtin___builtin_elementwise_minimumnum 1").length > 1 &&
        !((parts[0]!.splitOn "__builtin_elementwise_").length > 1)),
   check "the accepted builtins include them with the option only"
     ((Headers.acceptedBuiltinsFor Target.x86_64_linux (elementwise := true)).contains
        "__builtin_elementwise_maximum" &&
      !(Headers.acceptedBuiltinsFor Target.x86_64_linux).contains "__builtin_elementwise_maximum")]

def environment : List TestCase :=
  [check "the option round-trips through the environment's JSON"
     ((envOn.render.toOption.bind fun s => (Env.parse s).toOption).map (·.elementwiseBuiltins) == some true &&
      (envOff.render.toOption.bind fun s => (Env.parse s).toOption).map (·.elementwiseBuiltins) == some false),
   check "an environment written before the option reads as without it"
     (let s := envOn.render.toOption.getD ""
      let old := s.replace ",\"elementwiseBuiltins\":true" ""
      (old != s) && ((Env.parse old).toOption.map (·.elementwiseBuiltins)) == some false),
   check "a non-boolean option is refused"
     (let s := envOn.render.toOption.getD ""
      (Env.parse (s.replace "\"elementwiseBuiltins\":true" "\"elementwiseBuiltins\":1")).toOption.isNone),
   check "the option goes from the options to the environment and back"
     ((Env.ofOptions { elementwiseBuiltins := true }).elementwiseBuiltins &&
      envOn.toOptions.elementwiseBuiltins && !envOff.toOptions.elementwiseBuiltins),
   check "the CLI option" (match Cli.parseArgs ["--elementwise-builtins", "a.c"] with
     | .ok cfg => cfg.opts.elementwiseBuiltins
     | .error _ => false)]

/-! ## IEEE 754-2019 results and exceptions -/

def d (u : Nat) : FloatBits := .binary64 (BitVec.ofNat 64 u)
def f (u : Nat) : FloatBits := .binary32 (BitVec.ofNat 32 u)
def pz : FloatBits := d 0
def nz : FloatBits := d 0x8000000000000000
def one : FloatBits := d 0x3ff0000000000000
def two : FloatBits := d 0x4000000000000000
def qn : FloatBits := d 0x7ff8000000000000
def qn2 : FloatBits := d 0xfff8000000000001
def sn : FloatBits := d 0x7ff4000000000000

/-- `minMax` of `op` on both targets: the same result and exceptions. -/
def mm (op : MinMaxOp) (x y : FloatBits) : Option (FloatBits × Float.Fenv.Exc) :=
  let number := op matches .minimumNumber | .maximumNumber
  let max := op matches .maximum | .maximumNumber
  let a := Float.Fenv.minMax false number max x y
  if a == Float.Fenv.minMax true number max x y then a else none

def ieee : List TestCase :=
  [checkEq "minimum(+0, -0) is -0" (mm .minimum pz nz) (some (nz, 0)),
   checkEq "minimum(-0, +0) is -0" (mm .minimum nz pz) (some (nz, 0)),
   checkEq "maximum(-0, +0) is +0" (mm .maximum nz pz) (some (pz, 0)),
   checkEq "maximum(+0, -0) is +0" (mm .maximum pz nz) (some (pz, 0)),
   checkEq "minimumNumber(-0, +0) is -0" (mm .minimumNumber nz pz) (some (nz, 0)),
   checkEq "maximumNumber(-0, +0) is +0" (mm .maximumNumber nz pz) (some (pz, 0)),
   checkEq "minimum(1, 2) is 1" (mm .minimum one two) (some (one, 0)),
   checkEq "maximum(1, 2) is 2" (mm .maximum one two) (some (two, 0)),
   checkEq "minimum(qNaN, 1) is the NaN, without an exception" (mm .minimum qn one) (some (qn, 0)),
   checkEq "maximum(1, qNaN) is the NaN" (mm .maximum one qn) (some (qn, 0)),
   checkEq "minimum(sNaN, 1) is the quietened NaN, with invalid" (mm .minimum sn one)
     (some (d 0x7ffc000000000000, Float.Fenv.invalid)),
   checkEq "minimum(qNaN, qNaN') is the first" (mm .minimum qn qn2) (some (qn, 0)),
   checkEq "minimumNumber(qNaN, 1) is 1, without an exception" (mm .minimumNumber qn one) (some (one, 0)),
   checkEq "maximumNumber(1, qNaN) is 1" (mm .maximumNumber one qn) (some (one, 0)),
   checkEq "minimumNumber(sNaN, 1) is 1, with invalid" (mm .minimumNumber sn one)
     (some (one, Float.Fenv.invalid)),
   checkEq "maximumNumber(-0, sNaN) is -0, with invalid" (mm .maximumNumber nz sn)
     (some (nz, Float.Fenv.invalid)),
   checkEq "minimumNumber(qNaN, qNaN') is the first NaN" (mm .minimumNumber qn qn2) (some (qn, 0)),
   checkEq "maximumNumber(qNaN, sNaN) is a quiet NaN, with invalid"
     ((Float.Fenv.minMax false true true qn sn).map fun (r, e) => (r.isNaN && !r.isSNaN, e))
     (some (true, Float.Fenv.invalid)),
   checkEq "float: minimum(-0, +0) is -0" (mm .minimum (f 0x80000000) (f 0)) (some (f 0x80000000, 0)),
   checkEq "float: maximumNumber(sNaN, 1) is 1, with invalid" (mm .maximumNumber (f 0x7fa00000) (f 0x3f800000))
     (some (f 0x3f800000, Float.Fenv.invalid)),
   checkEq "a subnormal operand raises nothing C names" (mm .minimum (d 1) one) (some (d 1, 0)),
   checkEq "mixed formats are not an operation" (Float.Fenv.minMax false false false pz (f 0)) none,
   -- The targets differ in which NaN of two: x86-64 the first, AArch64 the
   -- first signalling one.
   checkEq "x86-64: minimum(qNaN, sNaN) is the first, quietened"
     ((Float.Fenv.minMax false false false qn sn).map (·.1)) (some qn),
   checkEq "AArch64: minimum(qNaN, sNaN) is the signalling one, quietened"
     ((Float.Fenv.minMax true false false qn sn).map (·.1)) (some (d 0x7ffc000000000000))]

/-! ## The checker, JSON and `--emit=c` -/

def prog (env : Env) (src : String) : Option Program := (elaborate env src).toOption.map (·.program)

def roundSrc : String :=
  "#pragma STDC FENV_ACCESS ON\n" ++
  "double a(double x, double y) { return __builtin_elementwise_minimum(x, y); }\n" ++
  "#pragma STDC FENV_ACCESS OFF\n" ++
  "double b(double x, double y) { return __builtin_elementwise_maximum(x, y) + __builtin_elementwise_minimumnum(y, x); }\n" ++
  "float c(float x, float y) { __builtin_elementwise_maximumnum(x, y); return __builtin_elementwise_maximumnum(x, 2.0f); }\n" ++
  "int main(void) { return a(1.0, 2.0) < b(1.0, 2.0) + c(1.0f, 0.0f); }\n"

/-- A program whose only builtin is in a discarded-value position, so that
the checker can refuse a changed node only by the builtin's own rule
(`BuiltinOK`), not by a use of its value. -/
def discardedSrc : String :=
  "void d(double x, double y) { __builtin_elementwise_minimum(x, y); }\n"

/-- The program with every elementwise builtin replaced by `f` of it. -/
def mutateBuiltins (p : Program) (f : Expr → Option Expr) : Program :=
  let r : Link.Remap := { comp := #[], enum := #[], sym := id, rewrite := some fun e =>
    match e.node with
    | .builtin (.elementwise _) .. => f e
    | _ => none }
  { p with functions := p.functions.map (Link.mapFunction r) }

/-- Whether the checker refuses a program by the rule of an elementwise
builtin. -/
def refusedByBuiltin (p : Program) : Bool :=
  match Check.checkWellTyped Target.x86_64_linux p with
  | .error e => has e.msg "builtin __builtin_elementwise_minimum: wrong operands or result type"
  | .ok () => false

def checking : List TestCase :=
  match prog envOn discardedSrc with
  | none => [check "the discarded-builtin program elaborates" false]
  | some p =>
  -- Another result type than the operands'.
  let retype := mutateBuiltins p fun e => match e.node with
    | .builtin b args n fe => some (.mk (.builtin b args n fe) (.ofType (.float .float)) .rvalue e.loc)
    | _ => none
  -- `long double` operands and result.
  let ld : QualType := .ofType (.float .longDouble)
  let widen := mutateBuiltins p fun e => match e.node with
    | .builtin b args n fe =>
      some (.mk (.builtin b (args.map fun a => .mk (.conv .usualArith a false false []) ld .rvalue a.loc) n fe)
        ld .rvalue e.loc)
    | _ => none
  -- Operands of different types.
  let mixed := mutateBuiltins p fun e => match e.node with
    | .builtin b args n fe =>
      some (.mk (.builtin b (args.modify 1 fun a => .mk (.conv .usualArith a false false [])
        (.ofType (.float .float)) .rvalue a.loc) n fe) e.ty .rvalue e.loc)
    | _ => none
  [check "the checker accepts the discarded builtin" (Check.checkWellTyped Target.x86_64_linux p matches .ok ()),
   check "the builtin rule refuses a result type other than the operands'" (refusedByBuiltin retype),
   check "the builtin rule refuses long double operands" (refusedByBuiltin widen),
   check "the builtin rule refuses operands of different types" (refusedByBuiltin mixed)]

def emitting : List TestCase :=
  let t := Target.x86_64_linux
  match prog envOn roundSrc with
  | none => [check "the round-trip program elaborates" false]
  | some p =>
  let out := Emit.emitC t Dialect.default p
  let unflagged := mutateBuiltins p fun e => match e.node with
    | .builtin b args n _ => some (.mk (.builtin b args n false) e.ty .rvalue e.loc)
    | _ => none
  [check "the checker accepts the elaborated program" (Check.checkWellTyped t p matches .ok ()),
   check "the JSON encoding round-trips" (JsonCodec.roundTrip p matches .ok _),
   check "the JSON encoding names the operation"
     (has (JsonCodec.encodeString p) "{\"kind\":\"elementwise\",\"op\":\"minimumNumber\"}"),
   check "the output defines each helper it calls, once, and no other"
     (Emit.Elementwise.helpers.all fun h =>
       let n := (out.splitOn s!"extern __inline__ __attribute__((__gnu_inline__, __always_inline__)) {if h.2.1 == .float then "float" else "double"} {Emit.Elementwise.helperName h}(").length - 1
       let used := [(MinMaxOp.minimum, FloatKind.double, true), (.maximum, .double, false),
         (.minimumNumber, .double, false), (.maximumNumber, .float, false)].contains h
       n == (if used then 1 else 0)),
   check "the builtin with the flag calls the helper in the scope of FENV_ACCESS ON"
     (has out "#pragma STDC FENV_ACCESS ON\n/* __builtin_elementwise_minimum on double: IEEE 754-2019 minimum, in the scope of FENV_ACCESS ON */"),
   check "the output has no builtin of Clang's" (!((out.splitOn "__builtin_elementwise").length > 1 &&
     (out.splitOn "(__builtin_elementwise").length > 1)),
   { name := "the output elaborates again, prints the same text, and has the same normal form"
     run := pure <| Id.run do
       for e in [envOn, envOff] do
         match elaborate e out "out.c" with
         | .error ds => return some s!"the output does not elaborate: {ds.toList.map (·.render)}"
         | .ok r =>
           if !r.diagnostics.isEmpty then return some s!"diagnostics: {r.diagnostics.toList.map (·.render)}"
           let out2 := Emit.emitC t Dialect.default r.program
           if out2 != out then return some "not a fixed point"
           if Emit.Normal.decls t r.program != Emit.Normal.decls t p then
             return some s!"the normal forms differ:\n{Emit.Normal.decls t p}\n--\n{Emit.Normal.decls t r.program}"
       return none },
   check "the normal form lists the builtins, not the helpers"
     (let n := Emit.Normal.decls t p
      (n.splitOn "__lean_cfront").length == 1 && (n.splitOn "(builtin LeanCFrontend.Ast.Builtin.elementwise").length > 1),
   check "the normal form tells the fenvAccess flag of a builtin"
     (Emit.Normal.decls t p != Emit.Normal.decls t unflagged)]

/-- The outcome kinds of the interpreter's observations of `src`
(`ub REASON`, `abort`, `exit N`), without locations and messages, sorted. -/
def outcomeKinds (src : String) : List String :=
  match prog envOn src with
  | none => ["does not elaborate"]
  | some p => ((Interp.run p Target.x86_64_linux {}).observations.toList.map fun o =>
      " ".intercalate ((o.outcome.render.splitOn " ").take 2)).mergeSort

/-- The operands are unsequenced (C11 6.5p2): a `__builtin_trap` in one
and a call of a pure function that stops with undefined behaviour in the
other are explored in both orders (the trap counts as a call, #241), and
so is a builtin whose operand traps, unsequenced with such a call. -/
def ordering : List TestCase :=
  [checkEq "a trap and a pure function returning a missing value"
     (outcomeKinds "double f(int x) { if (x) return 1; }
       double g(void) { return f(0); }
       int main(void) { return (int)__builtin_elementwise_minimum(g(), (__builtin_trap(), 0.0)); }")
     ["abort", "ub no-return-value"],
   checkEq "a trap and a pure function that overflows"
     (outcomeKinds "float g(void) { int x = 2147483647; return x + 1; }
       int main(void) { return (int)__builtin_elementwise_maximumnum((__builtin_trap(), 0.0f), g()); }")
     ["abort", "ub signed-overflow"],
   checkEq "a builtin with a trap in an operand, unsequenced with a pure function"
     (outcomeKinds "double f(int x) { if (x) return 1; }
       double g(void) { return f(0); }
       int main(void) { return (int)(g() + __builtin_elementwise_maximum(1.0, (__builtin_trap(), 0.0))); }")
     ["abort", "ub no-return-value"]]

def suites : List (String × List TestCase) :=
  [("elementwise builtins", elaboration ++ preprocessing ++ environment ++ ieee ++ checking ++ emitting ++ ordering)]

end LeanCFrontendTests.ElementwiseTests
