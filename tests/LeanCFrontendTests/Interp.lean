/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Harness
import LeanCFrontend

/-! Unit tests for the interpreter's helpers: the exploration order,
integer representations and `printf` formatting. The interpreter as a
whole is tested by `tests/interp/run.sh`. -/

namespace LeanCFrontendTests.InterpTests

open LeanCFrontend LeanCFrontend.Interp LeanCFrontend.Ast

def t := Target.x86_64_linux

def state : IState :=
  { ctx := mkCtx default t, cfg := {}, fuel := 1000 }

/-- `printf` of `fmt` with the given arguments, as a string (or the stop). -/
def printf (fmt : String) (args : Array (QualType × Value)) : String :=
  match (printfBytes fmt.toUTF8 args default).run state with
  | .ok (bs, _) _ => String.fromUTF8! bs
  | .error e _ => s!"stopped: {e.render}"

def intT := QualType.ofType (.int .int)
def longT := QualType.ofType (.int .long)
def uintT := QualType.ofType (.int .uint)
def dblT := QualType.ofType (.float .double)
def dbl (x : Int) : Value := .float (FloatBits.ofInt .binary64 x) false
/-- Bit patterns written as numbers are binary64 ones. -/
local instance : OfNat FloatBits n := ⟨.binary64 (BitVec.ofNat 64 n)⟩

def exploration : List TestCase :=
  [checkEq "no choices: done" (nextReplay #[]) none,
   checkEq "last choice exhausted" (nextReplay #[(1, 2)]) none,
   checkEq "increment the last open choice" (nextReplay #[(0, 2), (1, 2)]) (some #[1]),
   checkEq "deepest first" (nextReplay #[(0, 3), (0, 2)]) (some #[0, 1]),
   checkEq "after the deepest is exhausted" (nextReplay #[(0, 3), (1, 2)]) (some #[1])]

def representations : List TestCase :=
  [checkEq "toBits of -1" (toBits 32 (-1)) 0xffffffff,
   checkEq "ofBitsSigned" (ofBitsSigned 8 0xff) (-1),
   checkEq "wrap to signed char" (wrapKind t .schar 200) (-56),
   checkEq "wrap to unsigned short" (wrapKind t .ushort (-1)) 65535,
   checkEq "wrap to _Bool" (wrapKind t .bool 256) 1,
   checkEq "little-endian bytes" (leBytes 0x0102 2) #[.lit 2, .lit 1]]

def printfFormatting : List TestCase :=
  [checkEq "%d" (printf "%d|%5d|%-5d|%05d|%+d|% d" #[(intT, .int 42), (intT, .int (-42)), (intT, .int 7),
      (intT, .int (-7)), (intT, .int 3), (intT, .int 3)]) "42|  -42|7    |-0007|+3| 3",
   checkEq "precision on integers" (printf "%.3d|%.0d|%8.3x|%#o|%#X" #[(intT, .int 5), (intT, .int 0),
      (uintT, .int 255), (uintT, .int 8), (uintT, .int 255)]) "005||     0ff|010|0XFF",
   checkEq "%ld and %u of -1" (printf "%ld %u %hhu" #[(longT, .int (-1)), (uintT, .int 4294967295),
      (intT, .int 257)]) "-1 4294967295 1",
   checkEq "* width and precision" (printf "[%*d][%-*d][%.*f]" #[(intT, .int 4), (intT, .int 1),
      (intT, .int 3), (intT, .int 2), (intT, .int 2), (dblT, dbl 1)]) "[   1][2  ][1.00]",
   checkEq "%c and %%" (printf "%c%%%3c" #[(intT, .int 65), (intT, .int 66)]) "A%  B",
   checkEq "floats" (printf "%f %.2e %g %08.3f" #[(dblT, dbl 3), (dblT, dbl 12345),
      (dblT, dbl 100000000), (dblT, dbl (-2))]) "3.000000 1.23e+04 1e+08 -002.000",
   check "wrong argument type" ((printf "%d" #[(dblT, dbl 1)]).startsWith "stopped: ub printf-format"),
   check "missing argument" ((printf "%d %d" #[(intT, .int 1)]).startsWith "stopped: ub printf-format"),
   check "%n is unsupported" ((printf "%n" #[]).startsWith "stopped: unsupported printf-conversion"),
   checkEq "%a" (printf "%a|%.0a|%A|%#.0a|%010a|%+.2a" #[(dblT, .float 0x3FF8000000000000 false),
     (dblT, .float 0x3FF8000000000000 false), (dblT, .float 0x3FF8000000000000 false), (dblT, dbl 1),
     (dblT, dbl 0), (dblT, dbl (-2))]) "0x1.8p+0|0x2p+0|0X1.8P+0|0x1.p+0|0x00000p+0|-0x1.00p+1",
   checkEq "%a of subnormals, and ties to even" (printf "%a %.1a %.1a %.1a" #[(dblT, .float 1 false),
     (dblT, .float 0x3FF0800000000000 false), (dblT, .float 0x3FF1800000000000 false),
     (dblT, .float 0x7FEFFFFFFFFFFFFF false)]) "0x0.0000000000001p-1022 0x1.0p+0 0x1.2p+0 0x2.0p+1023"]

/-- The program of tests/emitc/progs/typedef_chains.c at depth `n`, without
its `#include` (the unit tests do not preprocess): a chain of `n`
typedefs, each a pointer to a function taking and returning the one
before, so that `T{n}` is about `2^n` nodes as a tree. -/
def chainProgram (n : Nat) : String :=
  let r (a b : Nat) : List Nat := (List.range (b + 1 - a)).map (· + a)
  "int printf(const char *, ...);\ntypedef int T0;\n" ++
  String.join ((r 1 n).map fun k => s!"typedef T{k - 1} (*T{k})(T{k - 1});\n") ++
  "static int __lcf_t1 = 1;\nstatic int inc(int x) { return x + __lcf_t1; }\n" ++
  String.join ((r 2 n).map fun k => s!"static T{k - 1} id{k}(T{k - 1} x) \{ return x; }\n") ++
  s!"struct S \{ T{n} top; T{n - 1} pair[2]; const T{n - 2} *ptr; };\n" ++
  s!"static struct S s = \{ id{n}, \{ id{n - 1}, id{n - 1} }, 0 };\n" ++
  s!"static T4 down(T{n} p, int n) \{\n  typedef int U0;\n" ++
  String.join ((r 1 n).map fun k => s!"  typedef U{k - 1} (*U{k})(U{k - 1});\n") ++
  s!"  U{n} u = 0;\n  (void)u;\n  T{n - 1} a[n];\n" ++
  s!"  for (int k = 0; k < n; k++) a[k] = p(id{n - 1});\n  T{n - 1} (*vla)[n] = &a;\n" ++
  "  return (T4)(*vla)[n - 1]" ++ String.join (((r 4 (n - 2)).reverse).map fun k => s!"(id{k})") ++
  ";\n}\nint main(void) {\n" ++ s!"  T{n} p{n} = s.top;\n" ++
  String.join (((r 2 (n - 1)).reverse).map fun k => s!"  T{k} p{k} = p{k + 1}(id{k});\n") ++
  s!"  T1 p1 = p2(inc);\n  T{n - 2} c = s.pair[1](id{n - 2});\n  s.ptr = &c;\n" ++
  "  T4 d = down(s.top, 3);\n  T3 e = d(id3);\n" ++
  s!"  printf(\"%d %d %d %d %d\\n\", p1(41), (*s.ptr)(id{n - 3}) == id{n - 3}, e == id3,\n" ++
  s!"         sizeof (T{n}) == sizeof (void (*)(void)), (int)((T{n - 3})0 == 0));\n" ++
  "  return p1(0) - 1;\n}\n"

/-- `chainProgram n`, elaborated, or its errors. -/
def chainElab (n : Nat) : Except String Ast.Program :=
  let opts : Options := { target := t }
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "t.c" (chainProgram n)
  let (p, ds2) := Elab.elaborate opts sys tu
  let ds := (ds ++ ds2).filter (·.severity == .error)
  if ds.isEmpty then .ok p else .error s!"diagnostics: {ds.toList.map (·.message)}"

/-- `src`, elaborated, or its errors. -/
def elabText (src : String) : Except String Ast.Program :=
  let opts : Options := { target := t }
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "t.c" src
  let (p, ds2) := Elab.elaborate opts sys tu
  let ds := (ds ++ ds2).filter (·.severity == .error)
  if ds.isEmpty then .ok p else .error s!"diagnostics: {ds.toList.map (·.message)}"

/-- Two chains of `n` typedefs of function types, declared separately (so
that their types are equal but not the same in memory), and a call through
a pointer of the second chain's type to a function of the first's. -/
def twoChainsProgram (n : Nat) : String :=
  let r (a b : Nat) : List Nat := (List.range (b + 1 - a)).map (· + a)
  String.join (["T", "U"].map fun c =>
    s!"typedef int {c}0;\n" ++
      String.join ((r 1 n).map fun k => s!"typedef {c}{k - 1} (*{c}{k})({c}{k - 1});\n")) ++
  s!"static T{n - 1} g(T{n - 1} x) \{ return x; }\n" ++
  -- Through a union, so that the elaborator compares no types of the two
  -- chains.
  s!"int main(void) \{\n  union \{ T{n} t; U{n} u; } x;\n  x.t = g;\n" ++
  s!"  return x.u((U{n - 1})0) != 0;\n}\n"

/-- A chain of `n` typedefs of function pointer types, each taking a pointer
to a struct of its own and the one before, and an object of the last: `n`
pointer types, each its own. -/
def structChainProgram (n : Nat) : String :=
  "struct S0;\ntypedef void (*F0)(struct S0 *);\n" ++
  String.join (((List.range n).drop 1).map fun k =>
    s!"struct S{k};\ntypedef void (*F{k})(struct S{k} *, F{k - 1});\n") ++
  s!"F{n - 1} obj;\nint main(void) \{ return 0; }\n"

/-- The program's run, or why it does not exit 0. -/
def exitsZero (p : Ast.Program) : Option String :=
  match (Interp.run p t {}).observations.toList with
  | [o] => if o.outcome.render == "exit 0" then none else some o.outcome.render
  | os => some s!"observations {os.map (·.outcome.render)}"

/-- The least time, in nanoseconds, of three runs of `p`. -/
def runTime (p : Ast.Program) : IO Nat := do
  let mut best := 0
  for i in [0:3] do
    let t0 ← IO.monoNanosNow
    let r ← IO.lazyPure fun _ => exitsZero p
    if let some e := r then throw (IO.userError e)
    let t1 ← IO.monoNanosNow
    best := if i == 0 then t1 - t0 else min best (t1 - t0)
  return best

/-- Types exponentially larger as trees than in memory (#298). The
interpreter finds the pointer types within the program's types walking each
node once (`PtrTypes`), and compares the types of a call through a pointer
through a memo of the pairs of function types compared (`compatCM`); the
JSON round trip compares the decoded program with the original through a
memo of the pairs of type nodes compared (`Ast.ProgramEq`). So a chain 64
deep runs, and round-trips, at once; and so does a call through a chain
declared separately from the function's. The pointer types of a chain of
`n` distinct ones are found in time linear in `n`: four times as long a
chain takes well under 16 times as long (time quadratic or worse in `n`
before). -/
def sharedTypes : List TestCase :=
  [{ name := "a chain of 64 typedefs of function types runs",
     run := pure <|
       match chainElab 64 with
       | .error e => some e
       | .ok p => match (Interp.run p t {}).observations.toList with
         | [o] =>
           if o.outcome.render == "exit 0" && String.fromUTF8! o.stdout == "42 1 1 1 1\n" then none
           else some s!"{o.outcome.render}: {String.fromUTF8! o.stdout}"
         | os => some s!"observations {os.map (·.outcome.render)}" },
   { name := "and its JSON round trip",
     run := pure <|
       match chainElab 64 with
       | .error e => some e
       | .ok p => match Ast.JsonCodec.roundTrip p with
         | .ok _ => none
         | .error e => some e },
   { name := "a call through a separately declared compatible chain of 64",
     run := pure <|
       match elabText (twoChainsProgram 64) with
       | .error e => some e
       | .ok p => exitsZero p },
   { name := "the pointer types of a chain of 2000 distinct ones, in linear time",
     run := do
       match elabText (structChainProgram 500), elabText (structChainProgram 2000) with
       | .ok a, .ok b =>
         let ta ← runTime a
         let tb ← runTime b
         if tb < 16 * ta + 20000000 then return none
         else return some s!"500 deep: {ta / 1000} us; 2000 deep: {tb / 1000} us"
       | .error e, _ | _, .error e => return some e }]


/-- With `-fpermissive`, an undeclared `alloca` in a GNU dialect is
implicitly declared with the builtin's type `void *(size_t)`, as in GCC 14,
so the first call and the later ones are all the builtin (#365): GCC's
program (`gcc14-gcc -std=gnu17 -fpermissive`) exits 0. (Not a program of
tests/interp/progs, whose corpus runs without `-fpermissive`.) -/
def permissiveAlloca : List TestCase :=
  let src := "static int f(int n) {\n" ++
    "  char *p = alloca(n); char *q = alloca(n + 1);\n" ++
    "  p[0] = 1; q[n] = 2; return p[0] + q[n] + (p != q);\n}\n" ++
    "int main(void) {\n  int t = 0;\n  for (int i = 1; i <= 3; i++) t += f(i);\n" ++
    "  char *r = alloca(2); r[1] = 7;\n  return !(t == 12 && r[1] == 7);\n}\n"
  let opts : Options := { target := t, permissive := true }
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "t.c" src
  let (p, ds2) := Elab.elaborate opts sys tu
  let errs := (ds ++ ds2).filter (·.severity == .error)
  [{ name := "an implicitly declared alloca with -fpermissive allocates on every call",
     run := pure <| if !errs.isEmpty then some s!"diagnostics: {errs.toList.map (·.message)}"
       else exitsZero p }]

def suites : List (String × List TestCase) :=
  [("interpreter exploration", exploration), ("interpreter representations", representations),
   ("interpreter printf", printfFormatting), ("interpreter on shared types", sharedTypes),
   ("interpreter: alloca with -fpermissive", permissiveAlloca)]

end LeanCFrontendTests.InterpTests
