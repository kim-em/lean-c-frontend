/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Harness
import LeanCFrontend

/-!
Unit tests for typedef names as a stable AST field (#193; `docs/AST.md`,
*Typedef names*): the outermost typedef name a type was written with, on
parameters (before the adjustment), results, members and declared objects;
each declaration's own spelling (`DeclLoc.spelling`) and the merged
entity's (its definition's, else its first declaration's); none of it part
of type identity; and the JSON round trip.
-/

namespace LeanCFrontendTests.TypedefTests

open LeanCFrontend LeanCFrontend.Ast

def env : Env := Env.x86_64LinuxGlibc #[]

def prog (src : String) : Except String Program :=
  match elaborate env src with
  | .ok e => .ok e.program
  | .error ds => .error s!"diagnostics: {ds.toList.map (·.render)}"

/-- `src` elaborates, and `test` holds of its program (`none`), or gives
what is wrong. -/
def onProg (name src : String) (test : Program → Option String) : TestCase :=
  { name, run := pure <| match prog src with
      | .ok p => test p
      | .error e => some e }

def fn (p : Program) (n : String) : Option FunctionDecl := p.functions.find? (·.name == n)
def obj (p : Program) (n : String) : Option GlobalVar := p.globals.find? (·.name == n)

def expect [BEq α] [Repr α] (what : String) (actual expected : α) : Option String :=
  if actual == expected then none
  else some s!"{what}: expected {repr expected}, got {repr actual}"

/-- The first failure of a list of checks. -/
def all (cs : List (Option String)) : Option String := cs.findSome? id

def paramNames (f : FunctionDecl) : List (Option String) := f.type.params.map (·.written)
def spellings (ds : Array DeclLoc) : List Spelling := ds.toList.map (·.spelling)

def distinguishable : TestCase :=
  onProg "a parameter written with a typedef is distinguishable from its expansion"
    "typedef struct S *P; void f(P a); void g(struct S *a);" fun p =>
    match fn p "f", fn p "g" with
    | some f, some g => all
      [expect "f's parameter" (paramNames f) [some "P"],
       expect "g's parameter" (paramNames g) [none],
       expect "f's declaration" (spellings f.declLocs) [{ params := #[some "P"] }],
       expect "g's declaration" (spellings g.declLocs) [{}],
       expect "the same type" (f.type.params.head!.same g.type.params.head!) true,
       expect "the same function type" (FunType.same f.type g.type) true]
    | _, _ => some "f or g missing"

def arrayAdjusted : TestCase :=
  onProg "an array typedef adjusted to a pointer keeps its name"
    "typedef int A[4]; typedef int F(int); int f(A a, F h) { return a[0] + h(1); }" fun p =>
    match fn p "f" with
    | some f =>
      let ps := f.type.params
      let body := f.body.map (·.params.toList.map (·.var.type.written))
      all
      [expect "parameter names" (paramNames f) [some "A", some "F"],
       expect "adjusted to pointers" (ps.map (·.ty matches .pointer _)) [true, true],
       expect "the body's parameters" body (some [some "A", some "F"]),
       expect "the definition's spelling" (spellings f.declLocs) [{ params := #[some "A", some "F"] }]]
    | none => some "f missing"

def redeclared : TestCase :=
  onProg "a function redeclared with different spellings"
    ("typedef long L; typedef long M; typedef long K;\n" ++
     "L f(L a, long b);\n" ++
     "long f(M x, M y);\n" ++
     "K f(long a, L b) { return 0; }\n" ++
     "long f(L, L);\n" ++
     "M g(L a); long g(long a); M g(M a);") fun p =>
    match fn p "f", fn p "g" with
    | some f, some g => all
      [expect "f's declarations" (spellings f.declLocs)
         [{ ret := some "L", params := #[some "L", none] }, { params := #[some "M", some "M"] },
          { ret := some "K", params := #[none, some "L"] }, { params := #[some "L", some "L"] }],
       expect "f takes its definition's spelling" (f.type.ret.written, paramNames f)
         (some "K", [none, some "L"]),
       expect "g takes its first declaration's spelling" (g.type.ret.written, paramNames g)
         (some "M", [some "L"]),
       expect "g's declarations" (spellings g.declLocs)
         [{ ret := some "M", params := #[some "L"] }, {}, { ret := some "M", params := #[some "M"] }]]
    | _, _ => some "f or g missing"

def unprototypedFirst : TestCase :=
  onProg "parameters' names from the first prototype after one without"
    "typedef int I; int f(); int f(I a); int f(int a);" fun p =>
    match fn p "f" with
    | some f => all
      [expect "parameter names" (paramNames f) [some "I"],
       expect "spellings" (spellings f.declLocs) [{}, { params := #[some "I"] }, {}]]
    | none => some "f missing"

def objects : TestCase :=
  onProg "objects, members and results"
    ("typedef int I; typedef I J; typedef int A[]; typedef int (*FP)(I);\n" ++
     "extern int x; extern I x; I x = 1;\n" ++
     "extern J y; int y;\n" ++
     "A z = { 1, 2 };\n" ++
     "struct S { I m; J *n; FP f; } s;\n" ++
     "const I c = 2;\n" ++
     "I r(void);\n" ++
     "typedef I Fn(void); Fn h;") fun p =>
    let w (n : String) := (obj p n).map (·.type.written)
    let members := (p.composites.find? (·.tag == some "S")).map fun c => c.members.toList.map (·.type.written)
    all
    [expect "x takes its definition's name" (w "x") (some (some "I")),
     expect "x's declarations" ((obj p "x").map (spellings ·.declLocs))
       (some [{}, { type := some "I" }, { type := some "I" }]),
     expect "y takes its first declaration's name" (w "y") (some (some "J")),
     expect "a completed array keeps its name" (w "z") (some (some "A")),
     expect "z is completed" ((obj p "z").map (·.type.ty matches .array _ (.fixed 2))) (some true),
     expect "members" members (some [some "I", none, some "FP"]),
     expect "a qualified typedef keeps its name" (w "c") (some (some "I")),
     expect "a result" ((fn p "r").map (·.type.ret.written)) (some (some "I")),
     expect "a function declared through a typedef"
       ((fn p "h").map (spellings ·.declLocs)) (some [{ type := some "Fn", ret := some "I" }])]

def blockScope : TestCase :=
  onProg "block-scope declarations"
    "typedef int I; void f(void) { static I s; extern I e; I l; (void)s; (void)e; (void)l; }" fun p =>
    let sp (n : String) := (p.globals.find? (·.name == n)).map (spellings ·.declLocs)
    all
    [expect "a static" (sp "s") (some [{ type := some "I" }]),
     expect "an extern" (sp "e") (some [{ type := some "I" }]),
     expect "a local" ((fn p "f").bind (·.body) |>.map (·.locals.toList.map (·.type.written)))
       (some [some "I"])]

def jsonRoundTrip : TestCase :=
  onProg "JSON round-trips typedef names and spellings"
    ("typedef int A[4]; typedef long L; typedef A *PA;\n" ++
     "L f(A a, L b, PA c); long f(int *a, long b, int (*c)[4]); L f(A a, L b, PA c) { return b; }\n" ++
     "extern L g; long g; struct T { L m; } t;") fun p =>
    let text := Ast.JsonCodec.encodeString p
    match Ast.JsonCodec.decodeString text with
    | .ok q => all
      [expect "decode (encode p) = p" (q == p) true,
       expect "f's spellings" ((fn q "f").map (spellings ·.declLocs))
         (some [{ ret := some "L", params := #[some "A", some "L", some "PA"] }, {},
                { ret := some "L", params := #[some "A", some "L", some "PA"] }]),
       expect "the encoding has the spellings"
         ((text.splitOn "\"spelling\":{\"ret\":\"L\",\"params\":[\"A\",\"L\",\"PA\"]}").length) 3]
    | .error e => some s!"decoding failed: {e.msg}"

/-- The JSON of `src`'s program with `old` replaced by `new` is refused,
with an error containing `frag`. -/
def refuses (name src old new frag : String) : TestCase :=
  { name, run := pure <| match prog src with
      | .error e => some e
      | .ok p =>
        let text := Ast.JsonCodec.encodeString p
        if (text.splitOn old).length < 2 then some s!"'{old}' not in the encoding" else
        match Ast.JsonCodec.decodeString (text.replace old new) with
        | .ok _ => some "accepted"
        | .error e => if (e.msg.splitOn frag).length > 1 then none else some s!"wrong error: {e.msg}" }

def decoding : List TestCase :=
  [refuses "an empty spelling is refused" "typedef int I; I v;"
     "\"spelling\":{\"type\":\"I\"}" "\"spelling\":{}" "an empty spelling",
   refuses "parameters without names are omitted" "typedef int I; void f(I);"
     "\"spelling\":{\"params\":[\"I\"]}" "\"spelling\":{\"params\":[null]}" "omitted when none"]

def modeNoOp : TestCase :=
  onProg "a mode that gives the type it applies to keeps the typedef name"
    ("typedef int I;\n" ++
     "void f(I a __attribute__((mode(SI))), I b __attribute__((mode(DI))));\n" ++
     "I x __attribute__((mode(SI)));") fun p =>
    match fn p "f" with
    | some f => all
      [expect "parameter names" (paramNames f) [some "I", none],
       expect "f's spelling" (spellings f.declLocs) [{ params := #[some "I", none] }],
       expect "x's name" ((obj p "x").map (·.type.written)) (some (some "I"))]
    | none => some "f missing"

def oldStyle : TestCase :=
  onProg "an old-style definition records its parameters' typedef names"
    ("typedef int I; typedef short S;\n" ++
     "int f(int); int f(x) I x; { return x; }\n" ++
     "int g(); int g(y) S y; { return y; }\n" ++
     "int h(int); int h(z) S z; { return z; }") fun p =>
    match fn p "f", fn p "g", fn p "h" with
    | some f, some g, some h => all
      [expect "f's parameter" (paramNames f) [some "I"],
       expect "f's spellings" (spellings f.declLocs) [{}, { params := #[some "I"] }],
       expect "g has no prototype" g.type.prototyped false,
       expect "g's spellings" (spellings g.declLocs) [{}, { params := #[some "S"] }],
       -- `S z` is promoted to `int`: the prototype's type is not `S`.
       expect "h's parameter" (paramNames h) [none],
       expect "h's parameter type" (h.type.params.map (·.ty)) [.int .int],
       expect "h's spellings" (spellings h.declLocs) [{}, { params := #[some "S"] }]]
    | _, _, _ => some "f, g or h missing"

/-- The message of the first diagnostic of `src`. -/
def firstMessage (src : String) : String :=
  match elaborate env src with
  | .ok e => (e.diagnostics[0]?.map (·.message)).getD ""
  | .error ds => (ds[0]?.map (·.message)).getD ""

def diagnostics : List TestCase :=
  [checkEq "an adjusted parameter is printed as a pointer"
     (firstMessage "typedef int A[4]; void h(double *); void k(A a) { h(a); }")
     "incompatible pointer types in argument 1: 'int *' to 'double *'",
   checkEq "a typedef of pointer type is printed by name"
     (firstMessage "typedef int *P; void h(double *); void k(P a) { h(a); }")
     "incompatible pointer types in argument 1: 'P' to 'double *'",
   checkEq "an array typedef of a block does not hide a pointer typedef"
     (firstMessage ("typedef int *P; void h(double *); void k(void) { typedef int P[4]; }\n" ++
       "void m(P a) { h(a); }"))
     "incompatible pointer types in argument 1: 'P' to 'double *'",
   checkEq "an array typedef of a block does not hide a pointer typedef of another type"
     (firstMessage ("typedef char *P; void h(double *); void k(void) { typedef int P[4]; }\n" ++
       "void m(P a) { h(a); }"))
     "incompatible pointer types in argument 1: 'P' to 'double *'",
   checkEq "a block's array typedef, adjusted, is printed as a pointer"
     (firstMessage ("typedef int *P; void h(double *);\n" ++
       "void k(void) { typedef char P[4]; void g(P a); h(g); }"))
     "incompatible pointer types in argument 1: 'void (*)(char *)' to 'double *'"]

def suites : List (String × List TestCase) :=
  [("typedef names", [distinguishable, arrayAdjusted, redeclared, unprototypedFirst, objects,
      blockScope, jsonRoundTrip, modeNoOp, oldStyle] ++ decoding ++ diagnostics)]

end LeanCFrontendTests.TypedefTests
