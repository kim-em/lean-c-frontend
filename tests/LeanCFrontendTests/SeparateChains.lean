/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Harness
import LeanCFrontend

/-!
Unit tests for two chains of typedefs of function types declared
separately (#329): `T{k}` and `U{k}`, each a pointer to a function taking
and returning the one before, so that the types are about `2^k` nodes as
trees, equal but for their typedef names, and share no node in memory.
The elaborator's compatibility (`Elab.compatibleType`) and composite type
(`Elab.compositeType`), type identity (`CType.same`, compiled as
`CType.sameP`), the checker's compatibility (`Check.compatB`, compiled as
`Check.compatBP`) and the printer's comparison without alignments
(`Emit.TypeNames.sameNoAlign`) compare each pair of their nodes once,
through a memo (`Ast.PairMemo`), so every use below, 64 deep, is
elaborated, checked and run at once (before, exponential in the depth:
2.7 s to elaborate and 5.4 s to check a cast 27 deep).
-/

namespace LeanCFrontendTests.SeparateChainTests

open LeanCFrontend LeanCFrontend.Ast

def env : Env := Env.x86_64LinuxGlibc #[]
def t := Target.x86_64_linux

/-- The two chains, `n` deep, the second from `ubase` (so that it is
compatible with the first exactly when `ubase` is `int`), and the function
`g` of type `T{n-1}(T{n-1})`. -/
def chains (n : Nat) (ubase : String := "int") : String :=
  let r : List Nat := (List.range n).map (· + 1)
  String.join ([("T", "int"), ("U", ubase)].map fun (c, b) =>
    s!"typedef {b} {c}0;\n" ++
      String.join (r.map fun k => s!"typedef {c}{k - 1} (*{c}{k})({c}{k - 1});\n")) ++
  s!"static T{n - 1} g(T{n - 1} x) \{ (void)x; return 0; }\n"

/-- `chains n ubase` and a `main` of `body`, in which `N` and `M` are the
depths `n` and `n - 1`. -/
def useProgram (n : Nat) (body : String) (ubase : String := "int") : String :=
  let body := (body.replace "N" (toString n)).replace "M" (toString (n - 1))
  chains n ubase ++ s!"int main(void) \{ {body} return 0; }\n"

/-- The uses of a `U` chain's types with `g`, of a `T` chain's type. -/
def uses : List (String × String) :=
  [("a cast", "UN pu = (UN)g; pu((UM)0);"),
   ("an initialisation", "UN pu = g; pu((UM)0);"),
   ("an assignment", "TN pt = g; UN pu; pu = pt; (void)pu;"),
   ("a conditional", "TN pt = g; UN pu = g; int c = 1; (void)(c ? pt : pu);"),
   ("a call of a conditional", "TN pt = g; UN pu = g; int c = 1; (c ? pu : pt)((TM)0);"),
   ("a comparison", "TN pt = g; UN pu = g; if (pt != pu) return 1;"),
   ("a generic selection", "TN pt = g; if (!_Generic(pt, UN: 1, default: 0)) return 1;"),
   ("a call with an argument", "UN pu = g; TM a = 0; pu(a);")]

/-- The redeclarations of an object, a function and an array with the two
chains' types. -/
def redeclarations (n : Nat) : List (String × String) :=
  [("an object", s!"extern T{n} v;\nextern U{n} v;\nT{n} v;\n"),
   ("a function", s!"T{n} f(T{n});\nU{n} f(U{n});\nT{n} f(T{n} x) \{ return x; }\n"),
   ("a function declared without a prototype first",
     s!"T{n} f();\nU{n} f(U{n});\nT{n} f(T{n} x) \{ return x; }\n"),
   ("an array", s!"extern T{n} a[];\nextern U{n} a[3];\nT{n} a[3];\n")]

/-- The program's run, or why it does not exit 0. -/
def exitsZero (p : Program) : Option String :=
  match (Interp.run p t {}).observations.toList with
  | [o] => if o.outcome.render == "exit 0" then none else some o.outcome.render
  | os => some s!"observations {os.map (·.outcome.render)}"

/-- `src` elaborates and is checked (`elaborate`), and `test` holds of its
program (`none`), or gives what is wrong. -/
def onProg (name src : String) (test : Program → Option String := fun _ => none) : TestCase :=
  { name, run := pure <| match elaborate env src with
      | .ok e => test e.program
      | .error ds => some s!"diagnostics: {ds.toList.map (·.render)}" }

def failsWith (name src id : String) : TestCase :=
  { name, run := pure <| match elaborate env src with
      | .ok _ => some s!"elaborated; expected [{id}]"
      | .error ds => if ds.any (·.id == id) then none else some s!"expected [{id}], got {ds.toList.map (·.id)}" }

def obj (p : Program) (n : String) : Option GlobalVar := p.globals.find? (·.name == n)
def fn (p : Program) (n : String) : Option FunctionDecl := p.functions.find? (·.name == n)

/-- Each use, 64 deep: elaborated, checked and run. -/
def compatibleUses : List TestCase :=
  uses.map fun (what, body) =>
    onProg s!"{what} between two chains 64 deep" (useProgram 64 body) exitsZero

/-- Each redeclaration, 64 deep: the composite type is the first
declaration's, with its typedef names (the definition's, `T`). -/
def compatibleRedeclarations : List TestCase :=
  (redeclarations 64).map fun (what, decls) =>
    onProg s!"the redeclaration of {what} between two chains 64 deep"
      (chains 64 ++ decls ++ "int main(void) { return 0; }\n") fun p =>
      match obj p "v", fn p "f", obj p "a" with
      | some v, _, _ =>
        if v.type.written == some "T64" then none else some s!"v written {v.type.written}"
      | _, some f, _ =>
        if f.type.params.map (·.written) == [some "T64"] && f.type.ret.written == some "T64" then none
        else some s!"f written {f.type.params.map (·.written)}, {f.type.ret.written}"
      | _, _, some a =>
        match a.type.ty with
        | .array e (.fixed 3) =>
          if e.written == some "T64" then none else some s!"a's element written {e.written}"
        | _ => some "a is not an array of 3"
      | _, _, _ => some "no redeclared entity"

/-- With the second chain from `long`, the two are incompatible: found as
quickly, 64 deep, where a conversion or a redeclaration needs them to be
compatible; an explicit cast does not. -/
def incompatible : List TestCase :=
  [onProg "a cast between incompatible chains 64 deep"
     (useProgram 64 "UN pu = (UN)g; (void)pu;" "long"),
   failsWith "an initialisation between incompatible chains 64 deep"
     (useProgram 64 "UN pu = g; (void)pu;" "long") "conv.incompatible-pointer",
   failsWith "a conditional between incompatible chains 64 deep"
     (useProgram 64 "TN pt = g; UN pu = 0; int c = 1; (void)(c ? pt : pu);" "long")
     "conv.incompatible-pointer",
   onProg "a generic selection between incompatible chains 64 deep"
     (useProgram 64 "TN pt = g; if (_Generic(pt, UN: 1, default: 0)) return 1;" "long") exitsZero,
   failsWith "the redeclaration of a function between incompatible chains 64 deep"
     (chains 64 "long" ++ "T64 f(T64);\nU64 f(U64);\nint main(void) { return 0; }\n")
     "decl.conflicting-types"]

/-- Two globals of the two chains' types, 64 deep (from `int` and from
`ubase`), and their types. -/
def globalTypes (ubase : String) : Except String (Program × CType × CType) :=
  match elaborate env (chains 64 ubase ++ "T64 x;\nU64 y;\nint main(void) { return 0; }\n") with
  | .ok e => match obj e.program "x", obj e.program "y" with
    | some x, some y => .ok (e.program, x.type.ty, y.type.ty)
    | _, _ => .error "x or y missing"
  | .error ds => .error s!"diagnostics: {ds.toList.map (·.render)}"

/-- The comparisons themselves, on the types of two globals. -/
def comparisons : List TestCase :=
  let cmp (name : String) (ubase : String) (f : Program → CType → CType → Bool) (expected : Bool) :
      TestCase :=
    { name, run := pure <| match globalTypes ubase with
        | .ok (p, a, b) => if f p a b == expected then none else some s!"not {expected}"
        | .error e => some e }
  [cmp "CType.same of two chains 64 deep" "int" (fun _ a b => a.same b) true,
   cmp "CType.same of two chains 64 deep that differ at their ends" "long" (fun _ a b => a.same b) false,
   cmp "Check.compatB of two chains 64 deep" "int" (fun p a b => Check.compatB t p a b) true,
   cmp "Check.compatB of two chains 64 deep that differ at their ends" "long"
     (fun p a b => Check.compatB t p a b) false,
   cmp "Check.eqEraseC of two chains 64 deep" "int" (fun _ a b => Check.eqEraseC a b) true,
   cmp "TypeNames.sameNoAlign of two chains 64 deep" "int"
     (fun _ a b => Emit.TypeNames.sameNoAlign a b) true,
   cmp "TypeNames.sameNoAlign of two chains 64 deep that differ at their ends" "long"
     (fun _ a b => Emit.TypeNames.sameNoAlign a b) false]

/-- The least time, in nanoseconds, of three elaborations of `src`. -/
def elabTime (src : String) : IO (Nat × Option String) := do
  let mut best := 0
  let mut err := none
  for i in [0:3] do
    let t0 ← IO.monoNanosNow
    let r ← IO.lazyPure fun _ => match elaborate env src with
      | .ok _ => none
      | .error ds => some s!"diagnostics: {ds.toList.map (·.render)}"
    let t1 ← IO.monoNanosNow
    err := r
    best := if i == 0 then t1 - t0 else min best (t1 - t0)
  return (best, err)

/-- Elaborating and checking every use and redeclaration at once takes
time linear in the depth: four times as deep takes well under 16 times as
long (exponential before). -/
def linear : TestCase :=
  { name := "every use and redeclaration, in time linear in the depth",
    run := do
      let prog (n : Nat) : String :=
        chains n ++ String.join ((redeclarations n).take 1 |>.map (·.2)) ++
          "int main(void) {\n" ++ String.join (uses.map fun (_, b) =>
            "  { " ++ (b.replace "N" (toString n)).replace "M" (toString (n - 1)) ++ " }\n") ++
          "  return 0;\n}\n"
      let (ta, ea) ← elabTime (prog 32)
      let (tb, eb) ← elabTime (prog 128)
      match ea, eb with
      | some e, _ | _, some e => return some e
      | none, none =>
        if tb < 16 * ta + 20000000 then return none
        else return some s!"32 deep: {ta / 1000} us; 128 deep: {tb / 1000} us" }

/-- Two chains `n` deep from `TI *` and `UI *`, with `TI` and `UI` both
`int`, the function `g`, and a `main` of `uses` conditionals between them:
the composite of the two chains' first levels is `TI *` (the first's
spelling), and must be the first's node, so that every level above shares
it and the checker's memos of types find it (Codex review of #329: a new
node there made checking one conditional 1.1 s at 24 deep). -/
def flatBaseProgram (n uses : Nat) : String :=
  "typedef int TI;\ntypedef int UI;\n" ++
  String.join (["T", "U"].map fun c =>
    s!"typedef {c}I *{c}0;\n" ++
      String.join (((List.range n).map (· + 1)).map fun k =>
        s!"typedef {c}{k - 1} (*{c}{k})({c}{k - 1});\n")) ++
  s!"static T{n - 1} g(T{n - 1} x) \{ (void)x; return 0; }\n" ++
  s!"int main(void) \{\n  T{n} pt = g; U{n} pu = g; int c = 1;\n" ++
  String.join (List.replicate uses s!"  (void)(c ? pt : pu);\n") ++ "  return 0;\n}\n"

/-- Two chains `n` deep and two function pointer types with `w` parameters
of the two chains' last types, each, and `uses` generic selections between
them: the comparisons of the two function types share one memo, so that
each pair of nodes is compared once and not once per parameter (Codex
review of #329: a fresh memo per parameter, O(w × n)). -/
def wideProgram (n w uses : Nat) : String :=
  let ps (c : String) := ", ".intercalate (List.replicate w s!"{c}{n}")
  chains n ++ s!"typedef void (*TW)({ps "T"});\ntypedef void (*UW)({ps "U"});\n" ++
  s!"void tw({ps "T"});\nvoid tw({ps "U"});\n" ++
  "int main(void) {\n  TW x = tw; UW y = tw;\n" ++
  String.join (List.replicate uses "  if (!_Generic(x, UW: 1, default: 0)) return 1;\n") ++
  "  (void)y;\n  return 0;\n}\n"

/-- The time of `prog small` and of `prog large`, four times as large,
within `factor` (the quadratic times grow by 16). -/
def scales (name : String) (prog : Nat → String) (small : Nat) (factor : Nat) : TestCase :=
  { name, run := do
      let (ta, ea) ← elabTime (prog small)
      let (tb, eb) ← elabTime (prog (4 * small))
      match ea, eb with
      | some e, _ | _, some e => return some e
      | none, none =>
        if tb < factor * ta + 20000000 then return none
        else return some s!"{small}: {ta / 1000} us; {4 * small}: {tb / 1000} us" }

def reviewed : List TestCase :=
  [onProg "a conditional between chains from typedefs of int * 64 deep"
     (flatBaseProgram 64 1) exitsZero,
   scales "conditionals between chains from typedefs of int *, in time linear in the depth"
     (flatBaseProgram · 16) 32 16,
   onProg "a generic selection between function types of 64 parameters of chains 64 deep"
     (wideProgram 64 64 1) exitsZero,
   scales "generic selections between function types of n parameters of chains n deep, in linear time"
     (fun n => wideProgram n n 32) 64 8]

/-! The entry points are the structural specifications, which the kernel
reduces (the compiled code computes them through the memos, `@[csimp]`). -/

example (s : Elab.State) : Elab.compositeType s (.int .int) (.int .int) = .int .int := rfl
example (s : Elab.State) :
    Elab.compositeType s (.pointer (.mk (.int .int) {} (some "TI")))
      (.pointer (.mk (.int .int) {} (some "UI"))) = .pointer (.mk (.int .int) {} (some "TI")) := rfl
example (s : Elab.State) : Elab.compatibleType s (.int .int) (.int .int) = true := rfl
example : Emit.TypeNames.sameNoAlign (.int .int) (.int .int) = true := rfl
example : CType.same (.int .int) (.int .int) = true := rfl

def suites : List (String × List TestCase) :=
  [("separately declared typedef chains",
    compatibleUses ++ compatibleRedeclarations ++ incompatible ++ comparisons ++ [linear] ++
      reviewed)]

end LeanCFrontendTests.SeparateChainTests
