/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Harness
import LeanCFrontendTests.Check
import LeanCFrontend

/-!
Unit tests for atomics and thread-local objects (milestone 9): the nodes
that the elaborator produces for atomic operations, the diagnostics, and
checker cases that must pass or fail.
-/

namespace LeanCFrontendTests.AtomicTests

open LeanCFrontend LeanCFrontend.Ast LeanCFrontend.Check
open LeanCFrontendTests.CheckTests (e lv local_ rd ic intT uintT longT voidT ptr ty pos var param fn prog
  gvar gi withGlobals pass reject)

/-- Elaborate preprocessed source in the default dialect. -/
def elabSrc (src : String) : Program × Array Diagnostic :=
  let (tu, ds, sys) := Syntax.parseTextFull Dialect.default "t.c" src
  let (p, eds) := Elab.elaborate {} sys tu
  (p, ds ++ eds)

mutual
/-- Every expression in an expression, in pre-order. -/
partial def exprs (x : Expr) : List Expr :=
  let kids : List Expr := match x.node with
    | .conv _ a _ _ _ | .unary _ _ a | .logNot a | .deref a _ | .addrOf a | .member a _ _ | .bitField a _ _
    | .vaArg a | .incDec _ _ a _ _ _ | .ptrIncDec _ _ a _ | .atomicLoad a _ _ => [a]
    | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
    | .comma a b | .assign a b | .compoundAssign _ _ a b .. | .ptrCompoundAssign a b _ _ | .intPtrAddAssign a b _ _
    | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _ => [a, b]
    | .vmPtrIncDec _ _ a b | .vlaBoundExpr _ a b => [a, b]
    | .cond a b c | .atomicCompareExchange a b c .. | .vmPtrAdd a b c _ | .vmPtrDiff a b c
    | .vmPtrCompoundAssign a b c _ => [a, b, c]
    | .call f args _ _ => f :: args.toList
    | .builtin _ args _ _ => args.toList
    | .stmtExpr _ body v => body.toList.flatMap stmtExprs ++ v.toList
    | _ => []
  x :: kids.flatMap exprs

partial def stmtExprs : Stmt → List Expr
  | .expr x | .ret (some x) => exprs x
  | .init _ steps => steps.toList.flatMap fun | .store _ v => exprs v | _ => []
  | .block _ b => b.toList.flatMap stmtExprs
  | .ite c a b => exprs c ++ stmtExprs a ++ stmtExprs b
  | .while c b | .switch c b => exprs c ++ stmtExprs b
  | .doWhile b c => stmtExprs b ++ exprs c
  | .for c s b _ => c.toList.flatMap exprs ++ s.toList.flatMap exprs ++ stmtExprs b
  | .case _ _ s | .default s | .label _ s => stmtExprs s
  | _ => []
end

/-- The expressions of function `f`'s body. -/
def bodyExprs (p : Program) (f : String) : List Expr :=
  match p.functions.find? (·.name == f) with
  | some fd => match fd.body with
    | some b => stmtExprs b.body
    | none => []
  | none => []

/-- Elaborate `src`, which must give no diagnostic and pass the checker, and
test the first node of function `f` that `sel` picks. The diagnostics
`allow` (warnings) are expected; with them, one must be reported. -/
def shape (name src f : String) (sel : ExprNode → Bool) (test : Expr → Bool)
    (allow : List String := []) : TestCase :=
  { name, run := pure <|
      let (p, ds) := elabSrc src
      let other := ds.filter fun d => !(allow.contains d.id && d.severity == .warning)
      if !other.isEmpty then some s!"diagnostics: {other.toList.map (·.message)}"
      else if !allow.isEmpty && ds.isEmpty then some s!"expected the warnings {allow}"
      else match checkWellTyped Target.x86_64_linux p with
        | .error err => some s!"checker: {err}"
        | .ok () =>
          match (bodyExprs p f).find? (sel ·.node) with
          | some x => if test x then none else some s!"unexpected node {repr x.node}"
          | none => some "no such node" }

/-- Elaborate `src`, which must give no diagnostic and pass the checker;
no node of function `f` may be one `sel` picks. -/
def noNode (name src f : String) (sel : ExprNode → Bool) : TestCase :=
  { name, run := pure <|
      let (p, ds) := elabSrc src
      if !ds.isEmpty then some s!"diagnostics: {ds.toList.map (·.message)}"
      else match checkWellTyped Target.x86_64_linux p with
        | .error err => some s!"checker: {err}"
        | .ok () =>
          match (bodyExprs p f).find? (sel ·.node) with
          | some x => some s!"unexpected node {repr x.node}"
          | none => none }

/-- Elaborate `src`; it must report the diagnostic `id`. -/
def diag (name src id : String) : TestCase :=
  { name, run := pure <|
      let (_, ds) := elabSrc src
      if ds.any (·.id == id) then none else s!"expected [{id}], got {ds.toList.map (·.id)}" }

def isLoad : ExprNode → Bool | .atomicLoad .. => true | _ => false
def isStore : ExprNode → Bool | .atomicStore .. => true | _ => false
def isRMW : ExprNode → Bool | .atomicRMW .. => true | _ => false
def isXchg : ExprNode → Bool | .atomicExchange .. => true | _ => false
def isCas : ExprNode → Bool | .atomicCompareExchange .. => true | _ => false
def isCall : ExprNode → Bool | .call .. => true | _ => false

/-- Whether an atomic node's `buffer` flag is `b`. -/
def isBuffer (b : Bool) (x : Expr) : Bool :=
  match x.node with
  | .atomicLoad _ _ f | .atomicStore _ _ _ f | .atomicExchange _ _ _ f
  | .atomicCompareExchange _ _ _ _ _ _ f _ => f == b
  | _ => false

/-- 30 nested `__auto_type` declarations in statement expressions: each
initialiser is elaborated once, not once per level of inference. -/
def nestedAutoType : String :=
  "int f(void) { __auto_type r = ({ __auto_type v29 = ({ __auto_type v28 = ({ __auto_type v27 = ({ __auto_type v26 = ({ __auto_type v25 = ({ __auto_type v24 = ({ __auto_type v23 = ({ __auto_type v22 = ({ __auto_type v21 = ({ __auto_type v20 = ({ __auto_type v19 = ({ __auto_type v18 = ({ __auto_type v17 = ({ __auto_type v16 = ({ __auto_type v15 = ({ __auto_type v14 = ({ __auto_type v13 = ({ __auto_type v12 = ({ __auto_type v11 = ({ __auto_type v10 = ({ __auto_type v9 = ({ __auto_type v8 = ({ __auto_type v7 = ({ __auto_type v6 = ({ __auto_type v5 = ({ __auto_type v4 = ({ __auto_type v3 = ({ __auto_type v2 = ({ __auto_type v1 = ({ __auto_type v0 = 1; v0; }); v1; }); v2; }); v3; }); v4; }); v5; }); v6; }); v7; }); v8; }); v9; }); v10; }); v11; }); v12; }); v13; }); v14; }); v15; }); v16; }); v17; }); v18; }); v19; }); v20; }); v21; }); v22; }); v23; }); v24; }); v25; }); v26; }); v27; }); v28; }); v29; }); return r; }"

/-- 30 structures, each with two members of the one before: the atomic
member check visits each composite once. -/
def sharedComposites : String :=
  "struct S0 { int a; };\n" ++
  String.join ((List.range 30).map fun i => s!"struct S{i + 1} \{ struct S{i} a, b; };\n") ++
  "struct S30 s;\n"

/-- A call of the function `f`. -/
def calls (f : String) (x : Expr) : Bool :=
  match x.node with
  | .call (.mk (.conv .functionDecay (.mk (.var (.global g _)) _ _ _) _ _ _) _ _ _) _ _ _ => g == f
  | _ => false

/-- A comma expression whose left operand is a call. -/
def callFirst (x : Expr) : Bool :=
  match x.node with
  | .comma a _ => (a.node matches .call ..)
  | _ => false

/-- A call of the generic `__atomic_compare_exchange` whose orders are not
both constants. -/
def casRuntimeOrders : ExprNode → Bool
  | .call (.mk (.conv .functionDecay (.mk (.var (.global g _)) _ _ _) _ _ _) _ _ _) args _ _ =>
    g == "__atomic_compare_exchange" &&
      !(args[4]?.any (·.node matches .intConst _)) && !(args[5]?.any (·.node matches .intConst _))
  | _ => false

/-- The units of `tests/emitc/multi/atomic_incomplete`, one of which never
completes the structure: linked, the atomic type of the formerly incomplete
pointee in `pass`'s type has the definition's layout, not 0 and 0. -/
def linkedAtomicLayout : TestCase :=
  { name := "linking gives an atomic type of a structure incomplete in its unit the definition's layout",
    run := pure <|
      let (a, da) := elabSrc "struct S { long v; }; _Atomic struct S g = { 5 }; _Atomic struct S *pass(_Atomic struct S *p);\n"
      let (b, db) := elabSrc "struct S; _Atomic struct S *pass(_Atomic struct S *p) { return p; }\n"
      if !(da ++ db).isEmpty then some s!"diagnostics: {(da ++ db).toList.map (·.message)}"
      else match Link.link #[a, b] with
        | .error e => some s!"link: {e}"
        | .ok p =>
          let ok := p.functions.all fun f => f.name != "pass" || match f.type.ret.ty with
            | .pointer (.mk (.atomic (.composite _) 8 8) _ _) => true
            | _ => false
          let found := p.functions.any (·.name == "pass")
          if !found then some "no function pass"
          else if !ok then some s!"the atomic pointee of pass's type has another layout"
          else match checkWellTyped Target.x86_64_linux p with
            | .error err => some s!"checker: {err}"
            | .ok () => none }

/-- Linking keeps a parameter's metadata: the `fenvAccess` flag of an old-style
`_Atomic float` parameter's entry conversion, and an outermost array bound. -/
def linkedParamMetadata : TestCase :=
  { name := "linking keeps the fenvAccess flag and the outer bound of parameters",
    run := pure <|
      let (a, da) := elabSrc "#pragma STDC FENV_ACCESS ON\nint g(x) _Atomic float x; { return x > 0; }\nint h(int a[3]) { return a[0]; }\n"
      let (b, db) := elabSrc "int g(); int h(int *); int main(void) { return g(1.0) + h(0); }\n"
      let params (p : Program) (n : String) : Array Param :=
        ((p.functions.find? (·.name == n)).bind (·.body)).map (·.params) |>.getD #[]
      let md (p : Program) := ((params p "g").map (·.fenvAccess), (params p "h").map (·.outerBound.isSome))
      if !(da ++ db).isEmpty then some s!"diagnostics: {(da ++ db).toList.map (·.message)}"
      else if md a != (#[true], #[true]) then some s!"unexpected unit metadata {md a}"
      else match Link.link #[a, b] with
        | .error e => some s!"link: {e}"
        | .ok p => if md p == md a then none else some s!"linked metadata {md p}" }

/-- A forward declaration linked with two different completions of its tag
(#474): one incomplete entry listing them (`linkedForward`), compatible with each
completion (and so are their atomic versions, whatever the sizes), the two
completions incompatible with each other; the linked program passes the
checker, and its JSON encoding round-trips. -/
def linkedForwardTwoCompletions : TestCase :=
  { name := "a forward declaration linked with two completions is compatible with each, not they with each other",
    run := pure <|
      let (a, da) := elabSrc "struct H; int f(struct H *); int g(struct H *); _Atomic struct H *h(void);
int main(void) { return f(0) + g(0) + (h() == 0); }
"
      let (b, db) := elabSrc "struct H { int a; }; int f(struct H *p) { return p ? p->a : 2; }
"
      let (c, dc) := elabSrc "struct H { long b; }; int g(struct H *p) { return p ? (int)p->b : 3; }
_Atomic struct H *h(void) { return 0; }
"
      if !(da ++ db ++ dc).isEmpty then some s!"diagnostics: {(da ++ db ++ dc).toList.map (·.message)}"
      else match Link.link #[a, b, c] with
        | .error e => some s!"link: {e}"
        | .ok p =>
          let ids := (List.range p.composites.size).filter fun i => p.composites[i]!.tag == some "H"
          let fwd := ids.filter fun i => !p.composites[i]!.linkedForward.isEmpty
          let full := ids.filter fun i => p.composites[i]!.complete
          let t := Target.x86_64_linux
          match fwd, full with
          | [x], [y, z] =>
            if !(compatB t p (.composite x) (.composite y) && compatB t p (.composite z) (.composite x)) then
              some "the forward declaration is not compatible with each completion"
            else if compatB t p (.composite y) (.composite z) then some "the two completions are compatible"
            else if !compatB t p (.atomic (.composite x) 0 0) (.atomic (.composite z) 8 8) then
              some "the atomic versions are not compatible"
            else if p.linkedTagCompat y z || a.composites.any (!·.linkedForward.isEmpty) then
              some "linkedTagCompat holds outside a linked forward declaration"
            else match checkWellTyped t p with
              | .error err => some s!"checker: {err}"
              | .ok () => if (JsonCodec.roundTrip p).toOption.isSome then none else some "the JSON round trip fails"
          | _, _ => some s!"expected one forward entry and two completions of H, got {fwd} and {full}" }

/-- Definitions of a structure compatible across units without being the
same type (#580): unit a leaves `struct H` incomplete, b and c complete it
differently, and each defines `struct S { struct H *h; }`, so a's `S` is
compatible with b's and c's, which are not compatible with each other.
Three complete entries of `S`, a's listing the other two
(`linkedCompatible`) and they listing a's only; the checker's `compatB`
follows them, the linked program passes the checker, and its JSON encoding
round-trips (the decoder checks the pairs). -/
def linkedCompatibleNonTransitive : TestCase :=
  { name := "a structure compatible with two definitions that are not compatible with each other",
    run := pure <|
      let (a, da) := elabSrc "struct H; struct S { struct H *h; }; int use(struct S *s) { return s->h != 0; }
"
      let (b, db) := elabSrc "struct H { int a; }; struct S { struct H *h; }; int use(struct S *);
int fb(void) { struct S s = { 0 }; return use(&s); }
"
      let (c, dc) := elabSrc "struct H { long b; }; struct S { struct H *h; }; int use(struct S *);
int main(void) { struct S s = { 0 }; return use(&s); }
"
      if !(da ++ db ++ dc).isEmpty then some s!"diagnostics: {(da ++ db ++ dc).toList.map (·.message)}"
      else match Link.link #[a, b, c] with
        | .error e => some s!"link: {e}"
        | .ok p =>
          let ids := (List.range p.composites.size).filter fun i => p.composites[i]!.tag == some "S"
          let t := Target.x86_64_linux
          match ids with
          | [x, y, z] =>
            let lc (i : Nat) := p.composites[i]!.linkedCompatible
            if lc x != #[y, z] || lc y != #[x] || lc z != #[x] then
              some s!"unexpected linkedCompatible lists {lc x}, {lc y}, {lc z}"
            else if !(compatB t p (.composite x) (.composite y) && compatB t p (.composite z) (.composite x)) then
              some "a's struct S is not compatible with each other definition"
            else if compatB t p (.composite y) (.composite z) then some "b's and c's struct S are compatible"
            else if a.composites.any (!·.linkedCompatible.isEmpty) then
              some "linkedCompatible set in a unit's own table"
            else match checkWellTyped t p with
              | .error err => some s!"checker: {err}"
              | .ok () => if (JsonCodec.roundTrip p).toOption.isSome then none else some "the JSON round trip fails"
          | _ => some s!"expected three entries of S, got {ids}" }

/-- Atomic versions of one structure laid out before and after its
completion (alignments 4 and 8) are compatible, as in GCC: assignments,
calls, comparisons and `?:` between them elaborate and pass the checker,
and the checker's `compatB` ignores the alignment, not the size. -/
def atomicVariantsCompatible : TestCase :=
  { name := "atomic versions of a structure with different alignments are compatible",
    run := pure <|
      let src := "struct S; _Atomic struct S *pe; struct S { int a, b; };\n" ++
        "volatile _Atomic struct S *pl; void f(volatile _Atomic struct S *p) { (void)p; }\n" ++
        "int g(void) { pl = pe; pe = (_Atomic struct S *)pl; f(pe); __typeof__(1 ? pe : pl) q = pl;\n" ++
        "  return (pe == pl) + (q == pe) + (int)__alignof__(*q); }\n"
      let (p, ds) := elabSrc src
      let a4 : CType := .atomic (.composite 0) 8 4
      let a8 : CType := .atomic (.composite 0) 8 8
      if !ds.isEmpty then some s!"diagnostics: {ds.toList.map (·.message)}"
      else if !compatB Target.x86_64_linux p a4 a8 then some "compatB rejects alignments 4 and 8"
      else if compatB Target.x86_64_linux p a4 (.atomic (.composite 0) 4 4) then
        some "compatB accepts atomic types of different sizes"
      else match checkWellTyped Target.x86_64_linux p with
        | .error err => some s!"checker: {err}"
        | .ok () => none }

/-- Run a linked program in the interpreter: its single observation. -/
def runLinked (units : Array String) : Option String × String :=
  let us := units.map elabSrc
  let ds := us.toList.flatMap (·.2.toList)
  if !ds.isEmpty then (some s!"diagnostics: {ds.map (·.message)}", "")
  else match Link.link (us.map (·.1)) with
    | .error e => (some s!"link: {e}", "")
    | .ok p => match checkWellTyped Target.x86_64_linux p with
      | .error err => (some s!"checker: {err}", "")
      | .ok () =>
        let r := Interp.run p Target.x86_64_linux {}
        match r.observations.toList with
        | [o] => (none, o.outcome.render)
        | os => (some s!"observations {os.map (·.outcome.render)}", "")

/-- Clang's scaled `__c11_atomic_fetch_add` on a pointer that is not
lock-free (through a packed member, aligned here) is the compare-exchange
loop, whose update computes on the address as the builtin's node does:
out of the array and back, from null too. GCC has no such builtin, so
this is not a GCC-compared program. -/
def scaledAddressLoop : TestCase :=
  { name := "the scaled compare-exchange loop of __c11_atomic_fetch_add computes on the address",
    run := pure <|
      let src := "struct __attribute__((packed)) pk { long pad; int *p; }; int a[4];\n" ++
        "_Alignas(8) struct pk k;\n" ++
        "int main(void) { _Atomic(int *) *pp = 0; (void)pp;\n" ++
        "  __c11_atomic_fetch_add((_Atomic(int *) *)&k.p, 3, 5);\n" ++
        "  int fromNull = (int)(unsigned long)k.p / 4;\n" ++
        "  k.p = a; __c11_atomic_fetch_add((_Atomic(int *) *)&k.p, 1000, 5);\n" ++
        "  __c11_atomic_fetch_sub((_Atomic(int *) *)&k.p, 998, 0); *k.p = 7;\n" ++
        "  return a[2] + 10 * (int)(k.p - a) + 30 * fromNull; }\n"
      let (p, _) := elabSrc src
      let loops := (bodyExprs p "main").any fun x => x.node matches .call ..
      let rmws := (bodyExprs p "main").any fun x => x.node matches .atomicRMW ..
      if !loops || rmws then some "the operations are not compare-exchange loops"
      else match runLinked #[src] with
        | (some err, _) => some err
        | (none, "exit 117") => none
        | (none, o) => some s!"observation {o}, expected exit 117" }

/-- A call across units between an `_Atomic struct S *` parameter declared
before `S` is completed (4-aligned) and one defined after (8-aligned):
compatible, so not an incompatible call (`Interp.compatT`). -/
def crossUnitAtomicCall : TestCase :=
  { name := "a call across units between atomic variants of different alignments is compatible",
    run := pure <|
      match runLinked #["struct S; void f(_Atomic struct S *p); struct S { int a, b; };\n" ++
          "int main(void) { f(0); return 3; }\n",
          "struct S { int a, b; }; void f(_Atomic struct S *p) { (void)p; }\n"] with
      | (some err, _) => some err
      | (none, "exit 3") => none
      | (none, o) => some s!"observation {o}, expected exit 3" }

/-- A scaled fetch (Clang's `__c11_atomic_fetch_add`) printed by
`--emit=c` multiplies its operand out in `size_t`, so it wraps as the
address arithmetic does: `4611686018427387905 * 4` is 4 modulo 2^64, one
element, in the original and in the re-elaborated output (where a signed
`long` product would overflow). -/
def scaledFetchEmit : TestCase :=
  { name := "--emit=c prints a scaled fetch with an unsigned product",
    run := pure <|
      let src := "_Atomic(int *) ap; int a[4];\n" ++
        "int main(void) { ap = a; __c11_atomic_fetch_add(&ap, 4611686018427387905L, 0); return (int)(ap - a); }\n"
      let (p, ds) := elabSrc src
      let out := Emit.emitC Target.x86_64_linux Dialect.default p
      -- (`elabSrc` does not preprocess: the order macro by hand.)
      let (q, qds) := elabSrc (out.replace "__ATOMIC_RELAXED" "0")
      let run (p : Program) : String :=
        match (Interp.run p Target.x86_64_linux {}).observations.toList with
        | [o] => o.outcome.render
        | os => s!"{os.map (·.outcome.render)}"
      if !ds.isEmpty || !qds.isEmpty then some s!"diagnostics: {(ds ++ qds).toList.map (·.message)}"
      else if run p != "exit 1" then some s!"the original gives {run p}"
      else if run q != "exit 1" then some s!"the --emit=c output gives {run q}:\n{out}"
      else none }

/-- The observation of the single run of `p` in the interpreter. -/
def runOne (p : Program) : String :=
  match (Interp.run p Target.x86_64_linux {}).observations.toList with
  | [o] => o.outcome.render
  | os => s!"{os.map (·.outcome.render)}"

/-- `p`, which must pass the checker, and its `--emit=c` output,
elaborated again without diagnostics, must both give `want`. -/
def emitAgrees (p : Program) (want : String) : Option String :=
  match checkWellTyped Target.x86_64_linux p with
  | .error err => some s!"checker: {err}"
  | .ok () =>
    let out := Emit.emitC Target.x86_64_linux Dialect.default p
    let (q, qds) := elabSrc out
    if !qds.isEmpty then some s!"diagnostics: {qds.toList.map (·.message)}\n{out}"
    else if runOne p != want then some s!"the program gives {runOne p}"
    else if runOne q != want then some s!"the --emit=c output gives {runOne q}:\n{out}"
    else none

/-- Rewrite the expressions of the statements of function `f` that `g`
picks, looking through conversions and the right operands of
assignments, and through blocks, `vlaExit`, expression and `return`
statements (enough for the tests' bodies). -/
partial def rewriteIn (g : Expr → Option Expr) (p : Program) (f : String) : Program :=
  let rec re (x : Expr) : Expr := match g x with
    | some y => y
    | none => match x with
      | .mk (.conv k a c fa _) t cat l => .mk (.conv k (re a) c fa []) t cat l
      | .mk (.assign a b) t cat l => .mk (.assign a (re b)) t cat l
      | _ => x
  let rec rs : Stmt → Stmt
    | .expr x => .expr (re x)
    | .ret (some x) => .ret (some (re x))
    | .block ls b => .block ls (b.map rs)
    | .vlaExit ns j => .vlaExit ns (rs j)
    | s => s
  { p with functions := p.functions.map fun fd =>
      if fd.name == f then { fd with body := fd.body.map fun b => { b with body := rs b.body } } else fd }

/-- `__sync_val_compare_and_swap`'s comma `(cas, lit)` with the
compare-exchange converted to `void` and back: no longer the pattern
`--emit=c` prints as the builtin, so printed by the fallback. -/
def unpattern (x : Expr) : Option Expr :=
  match x with
  | .mk (.comma a@(.mk (.atomicCompareExchange _ _ _ _ _ _ _ true) _ _ _) b) t cat l =>
    some (.mk (.comma (.mk (.conv .toVoid a false false []) (ty .void) .rvalue a.loc) b) t cat l)
  | _ => none

/-- The write-back fallback evaluates `desired` before it reads `expected`,
as the node evaluates its operands before the operation: `y = 5, x = 4,
z = cas(y, x, (x = 5, 6))` exchanges (`expected` is 5 when it is read),
so `z * 100 + y * 10 + x` is 165. -/
def writeBackEmitOrder : TestCase :=
  { name := "--emit=c's write-back compare-exchange evaluates desired before reading expected",
    run := pure <|
      let boolT := ty (.int .bool)
      let yL := local_ "y" intT
      let xL := local_ "x" intT
      let zL := local_ "z" intT
      let set (l : Expr) (v : Expr) : Stmt := .expr (e (.assign l v) intT)
      let d := e (.comma (e (.assign xL (ic 5)) intT) (ic 6)) intT
      let cas := e (.conv .assign
        (e (.atomicCompareExchange yL xL d false .seqCst .seqCst false true) boolT) false false []) intT
      let add (a b : Expr) : Expr := e (.arith .add (.signed 32) a b false) intT
      let mul (a : Expr) (k : Int) : Expr := e (.arith .mul (.signed 32) a (ic k) false) intT
      emitAgrees (prog #[fn "main" (.mk intT [] false true) #[] #[var "y" intT, var "x" intT, var "z" intT]
        (some (.block #["y", "x", "z"] #[set yL (ic 5), set xL (ic 4), set zL cas,
          .ret (some (add (add (mul (rd zL) 100) (mul (rd yL) 10)) (rd xL)))]))]) "exit 165" }

/-- The write-back fallback evaluates each address once, also one of
variably modified type, whose `__typeof__` GCC evaluates: `c` is
incremented once, and `p` exchanged, so 11. -/
def writeBackEmitVM : TestCase :=
  { name := "--emit=c's write-back compare-exchange evaluates a variably modified address once",
    run := pure <|
      let src := "int f(int n) { int a[2][n]; int (*p)[n] = a, (*q)[n] = a; int c = 0; int (*r)[n];\n" ++
        "  r = __sync_val_compare_and_swap(++c ? &p : &q, a, a + 1);\n" ++
        "  return c * 10 + (p == a + 1) + 2 * (r != a); }\n" ++
        "int main(void) { return f(2); }\n"
      let (p, ds) := elabSrc src
      if !ds.isEmpty then some s!"diagnostics: {ds.toList.map (·.message)}"
      else emitAgrees (rewriteIn unpattern p "f") "exit 11" }

/-- The write-back fallback's own names do not hide the program's: here
`desired` reads a local named `__lcf_cas_p`, 3, which is stored. -/
def writeBackEmitNames : TestCase :=
  { name := "--emit=c's write-back compare-exchange does not hide the program's names",
    run := pure <|
      let boolT := ty (.int .bool)
      let yL := local_ "y" intT
      let xL := local_ "x" intT
      let pL := local_ "__lcf_cas_p" intT
      let set (l : Expr) (v : Expr) : Stmt := .expr (e (.assign l v) intT)
      let cas := e (.atomicCompareExchange yL xL (rd pL) false .seqCst .seqCst false true) boolT
      emitAgrees (prog #[fn "main" (.mk intT [] false true) #[] #[var "y" intT, var "x" intT, var "__lcf_cas_p" intT]
        (some (.block #["y", "x", "__lcf_cas_p"] #[set yL (ic 5), set xL (ic 5), set pL (ic 3),
          .expr (e (.conv .toVoid cas false false []) (ty .void)), .ret (some (rd yL))]))]) "exit 3" }

/-- `__sync_val_compare_and_swap`'s comma `(cas, lit)` as `((cas, lit),
lit)`: the literal is read again, so `--emit=c` must declare it, and
print the inner comma as written, not as the builtin. -/
def rereadLit (x : Expr) : Option Expr :=
  match x with
  | .mk (.comma a@(.mk (.atomicCompareExchange _ _ _ _ _ _ _ true) _ _ _) b) t cat l =>
    some (.mk (.comma (.mk (.comma a b) t cat l) b) t cat l)
  | _ => none

/-- `--emit=c` prints `__sync_val_compare_and_swap`'s pattern as the
builtin, without declaring its compound literal, only when nothing else
reads the literal. -/
def syncValLiteralReread : TestCase :=
  { name := "--emit=c declares __sync_val_compare_and_swap's literal when something else reads it",
    run := pure <|
      let src := "long l = 5;\nint main(void) { long r; r = __sync_val_compare_and_swap(&l, 5, 6);\n" ++
        "  return (int)(r * 10 + l); }\n"
      let (p, ds) := elabSrc src
      if !ds.isEmpty then some s!"diagnostics: {ds.toList.map (·.message)}"
      else emitAgrees (rewriteIn rereadLit p "main") "exit 56" }

/-- A write-back compare-exchange outside the pattern of
`__sync_val_compare_and_swap` (decoded JSON could hold one): `--emit=c`
prints it as a statement expression around that builtin, which writes the
old value to `expected` in either case. `int main(void) { int y = 5, x =
5, z; z = cas(y, x, 6); z += 2 * cas(y, x, 7); return z * 100 + y * 10 +
x; }`: the first exchanges (y 6), the second fails (x 6), so 166. -/
def writeBackEmit : TestCase :=
  { name := "--emit=c prints a write-back compare-exchange outside __sync_val_compare_and_swap's pattern",
    run := pure <|
      let boolT := ty (.int .bool)
      let yL := local_ "y" intT
      let xL := local_ "x" intT
      let zL := local_ "z" intT
      let cas (d : Int) : Expr := e (.conv .assign
        (e (.atomicCompareExchange yL xL (ic d) false .seqCst .seqCst false true) boolT) false false []) intT
      let set (l : Expr) (v : Expr) : Stmt := .expr (e (.assign l v) intT)
      let add (a b : Expr) : Expr := e (.arith .add (.signed 32) a b false) intT
      let mul (a : Expr) (k : Int) : Expr := e (.arith .mul (.signed 32) a (ic k) false) intT
      let p := prog #[fn "main" (.mk intT [] false true) #[] #[var "y" intT, var "x" intT, var "z" intT]
        (some (.block #["y", "x", "z"] #[set yL (ic 5), set xL (ic 5), set zL (cas 6),
          set zL (add (rd zL) (mul (cas 7) 2)),
          .ret (some (add (add (mul (rd zL) 100) (mul (rd yL) 10)) (rd xL)))]))]
      let run (p : Program) : String :=
        match (Interp.run p Target.x86_64_linux {}).observations.toList with
        | [o] => o.outcome.render
        | os => s!"{os.map (·.outcome.render)}"
      match checkWellTyped Target.x86_64_linux p with
      | .error err => some s!"checker: {err}"
      | .ok () =>
        let out := Emit.emitC Target.x86_64_linux Dialect.default p
        let (q, qds) := elabSrc out
        if !qds.isEmpty then some s!"diagnostics: {qds.toList.map (·.message)}\n{out}"
        else if run p != "exit 166" then some s!"the program gives {run p}"
        else if run q != "exit 166" then some s!"the --emit=c output gives {run q}:\n{out}"
        else none }

/-- The operand of the first `atomicRMW` of `f`'s body: no pointer converted
to a signed integer type (#146), and of type `unsigned long`. -/
def addressOperandUnsigned (src f : String) : TestCase :=
  shape s!"the operand of an address fetch builtin is an unsigned long, not an address converted to long ({f})"
    src f isRMW fun x => match x.node with
      | .atomicRMW (.ptrAdd 1 _ true) _ v _ _ =>
        v.ty.ty == .int .ulong && !(exprs v).any fun y =>
          y.node matches .conv .pointerToInt .. && y.ty.ty != .int .ulong
      | _ => false

/-- The operand of the first `atomicRMW` of `f`'s body, an `_Atomic` pointer
to a variable length array updated by an operator: the byte offset in
`long` (`ptrdiff_t`), computed without an address, so that a negative
offset is not an address converted to `long`, which C11 6.3.2.3p6 leaves
undefined (#186). -/
def vmOffsetSigned (src f : String) : TestCase :=
  shape s!"an atomic VLA pointer's byte offset is a ptrdiff_t, not an address converted to long ({f})"
    src f isRMW fun x => match x.node with
      | .atomicRMW (.ptrAdd 1 _ false) _ v _ _ =>
        v.ty.ty == .int .long && !(exprs v).any fun y =>
          (y.node matches .conv .pointerToInt .. | .conv .intToPointer ..)
      | _ => false

/-- K&R parameters of `f`: their incoming types. -/
def knrIncoming (name src f : String) (want : List CType) : TestCase :=
  { name, run := pure <|
      let (p, ds) := elabSrc src
      if !ds.isEmpty then some s!"diagnostics: {ds.toList.map (·.message)}"
      else match checkWellTyped Target.x86_64_linux p with
        | .error err => some s!"checker: {err}"
        | .ok () => match p.functions.find? (·.name == f) |>.bind (·.body) with
          | some b =>
            let got := b.params.toList.map (·.incoming.ty)
            if got == want then none else some s!"incoming types {repr got}"
          | none => some "no body" }

/-- `__sync_val_compare_and_swap` on an object that is not lock-free
(`syncValCasLoop`) evaluates its operands before the loop's statement
expression, in the enclosing expression's scope (#163 review): a compound
literal operand lives on after the call, also in the `--emit=c` output,
and an operand's side effect is unsequenced with a sibling's read. -/
def syncValCasScope : List TestCase :=
  [{ name := "a compound literal operand of __sync_val_compare_and_swap on a packed member outlives the call",
     run := do
      let (p, ds) := elabSrc ("struct __attribute__((packed)) s { char c; const int *v; } s;\n" ++
        "int main(void) { __sync_val_compare_and_swap(&s.v, 0, &(const int){42}); return *s.v; }")
      if !ds.isEmpty then return some s!"diagnostics: {ds.toList.map (·.message)}"
      return emitAgrees p "exit 42" },
   { name := "an operand's side effect in __sync_val_compare_and_swap on a packed member is unsequenced with a sibling read",
     run := do
      let (p, ds) := elabSrc ("struct __attribute__((packed)) s { char c; long l; } s;\n" ++
        "int main(void) { long old = 0; return (int)(__sync_val_compare_and_swap(&s.l, old++, 1) + old); }")
      if !ds.isEmpty then return some s!"diagnostics: {ds.toList.map (·.message)}"
      let r := runOne p
      return if r.startsWith "ub unsequenced" then none else some s!"the program gives {r}" }]

def elabTests : List TestCase :=
  syncValCasScope ++
  [shape "__atomic_fetch_or on a packed int computes new |= val in unsigned int, converting as if by assignment"
     "struct __attribute__((packed)) p { char c; int i; } s; void f(unsigned v) { __atomic_fetch_or(&s.i, v, 5); }" "f"
     (· matches .compoundAssign ..)
     (·.node matches .compoundAssign .bitOr (.unsigned 32) _ _ ⟨.int .uint, _, _⟩ .assign .assign _),
   shape "__atomic_clear of a volatile object stores through a volatile lvalue (#144)"
     "volatile _Atomic _Bool flag; void f(void) { __atomic_clear(&flag, 5); }" "f" isStore
     (fun x => match x.node with | .atomicStore o _ _ _ => o.ty.quals.volatile | _ => false),
   shape "__atomic_test_and_set of a volatile object exchanges through a volatile lvalue (#144)"
     "volatile _Bool flag; _Bool f(void) { return __atomic_test_and_set(&flag, 5); }" "f" isXchg
     (fun x => match x.node with | .atomicExchange o _ _ _ => o.ty.quals.volatile | _ => false),
   shape "__atomic_clear of an object that is not volatile does not access a volatile lvalue"
     "_Bool flag; void f(void) { __atomic_clear(&flag, 5); }" "f" isStore
     (fun x => match x.node with | .atomicStore o _ _ _ => !o.ty.quals.volatile | _ => false),
   shape "atomic_flag_clear through a void * stores through a volatile lvalue, as its volatile atomic_flag * parameter does (#177)"
     "void *vp; void f(void) { __atomic_clear(vp, 5); }" "f" isStore
     (fun x => match x.node with | .atomicStore o _ _ _ => o.ty.quals.volatile | _ => false),
   shape "atomic_flag_test_and_set through a void * exchanges through a volatile lvalue (#177)"
     "void *vp; _Bool f(void) { return __atomic_test_and_set(vp, 5); }" "f" isXchg
     (fun x => match x.node with | .atomicExchange o _ _ _ => o.ty.quals.volatile | _ => false),
   shape "atomic_flag_clear of an atomic_flag that is not volatile stores through a volatile lvalue (#177)"
     "typedef _Atomic struct { _Bool v; } flag_t; flag_t b; void f(void) { __atomic_clear(&b, 5); }" "f" isStore
     (fun x => match x.node with | .atomicStore o _ _ _ => o.ty.quals.volatile | _ => false),
   vmOffsetSigned "int f(int n) { int a[2][n]; int (*_Atomic p)[n] = a + 1; p += -1; return p == a; }" "f",
   vmOffsetSigned "int g(int n, int k) { int a[2][n]; int (*_Atomic p)[n] = a; p -= -k; return p == a + 1; }" "g",
   addressOperandUnsigned "int *p; void f(void) { __atomic_fetch_add(&p, -4, 0); }" "f",
   addressOperandUnsigned "int *p, *q; void f(void) { __atomic_fetch_sub(&p, q, 0); }" "f",
   addressOperandUnsigned "_Atomic(char *) p; void f(int n) { __atomic_add_fetch(&p, -n, 5); }" "f",
   shape "__atomic_is_lock_free evaluates a pointer with side effects (#147)"
     "_Atomic int x; int side; int f(void) { return __atomic_is_lock_free(4, (++side, &x)); }" "f"
     (· matches .comma (.mk (.conv .toVoid ..) ..) (.mk (.intConst 1) ..)) (fun _ => true),
   shape "__atomic_clear of an atomic_flag with memory_order_consume is a seq_cst store (#149)"
     "typedef _Atomic struct { _Bool v; } flag_t; flag_t b; void f(void) { __atomic_clear(&b, 1); }" "f" isStore
     (·.node matches .atomicStore _ _ .seqCst _) ["atomic.clear-consume"],
   diag "__atomic_clear of a _Bool with memory_order_consume is rejected (#149)"
     "_Bool b; void f(void) { __atomic_clear(&b, 1); }" "atomic.invalid-order",
   noNode "__atomic_is_lock_free does not evaluate p++, as GCC (#147)"
     "int *p; int f(void) { return __atomic_is_lock_free(4, p++); }" "f"
     (· matches .ptrIncDec ..),
   shape "__atomic_is_lock_free evaluates all of a comma expression, as GCC (#147)"
     "int *p, side; int f(void) { return __atomic_is_lock_free(4, (side++, p++)); }" "f"
     (· matches .ptrIncDec ..) (fun _ => true),
   noNode "__atomic_is_lock_free does not evaluate a subscript's comma, as GCC (#147)"
     "int a[2], side; int f(void) { return __atomic_is_lock_free(4, &a[(side++, 1)]); }" "f"
     (· matches .incDec ..),
   noNode "__atomic_is_lock_free of a volatile object's address is a constant (#147)"
     "volatile int x; enum { yes = __atomic_is_lock_free(4, &x) }; int f(void) { return yes; }" "f"
     (fun _ => false),
   shape "a side-effect-free run-time order of a fetch builtin is still evaluated (#152)"
     "int x; int f(int p) { return __atomic_fetch_add(&x, 1, p); }" "f"
     (· matches .comma (.mk (.conv .toVoid (.mk (.arith .add ..) ..) _ _ _) ..) _) (fun _ => true),
   shape "a side-effect-free run-time order of a fence is still evaluated (#152)"
     "void f(int p) { __atomic_thread_fence(p); }" "f"
     (· matches .comma (.mk (.conv .toVoid ..) ..) (.mk (.atomicFence .seqCst) ..)) (fun _ => true),
   shape "a side-effect-free run-time weak argument is still evaluated (#158)"
     "int x, w; _Bool f(int *e) { return __atomic_compare_exchange_n(&x, e, 1, w, 5, 5); }" "f"
     (· matches .comma (.mk (.conv .toVoid (.mk (.arith .add ..) ..) _ _ _) ..) _) (fun _ => true),
   noNode "the weak argument of a 24-byte generic compare-exchange is dropped, as GCC (#160)"
     "struct s { char b[24]; } o, e, d; int f(int n) { return __atomic_compare_exchange(&o, &e, &d, n++, 5, 5); }" "f"
     (· matches .incDec ..),
   shape "the weak argument of a 16-byte generic compare-exchange is evaluated"
     "struct s { char b[16]; } o, e, d; int f(int n) { return __atomic_compare_exchange(&o, &e, &d, n++, 5, 5); }" "f"
     (· matches .incDec ..) (fun _ => true),
   shape "a generic load of a _Bool is a buffer form, copying its bytes (#154)"
     "_Bool x, out; void f(void) { __atomic_load(&x, &out, 0); }" "f" isLoad (isBuffer true),
   shape "a generic store of a _Bool is a buffer form (#154)"
     "_Bool x, v; void f(void) { __atomic_store(&x, &v, 5); }" "f" isStore (isBuffer true),
   shape "a generic load of an int is a buffer form (#154)"
     "int x, out; void f(void) { __atomic_load(&x, &out, 0); }" "f" isLoad (isBuffer true),
   shape "a generic exchange is a buffer form (#154)"
     "int x, v, r; void f(void) { __atomic_exchange(&x, &v, &r, 5); }" "f" isXchg (isBuffer true),
   shape "a generic compare-exchange is a buffer form (#154)"
     "int x, e, d; _Bool f(void) { return __atomic_compare_exchange(&x, &e, &d, 0, 5, 5); }" "f" isCas
     (isBuffer true),
   shape "__atomic_store_n is not a buffer form"
     "int x; void f(int v) { __atomic_store_n(&x, v, 5); }" "f" isStore (isBuffer false),
   shape "__atomic_load_n is not a buffer form"
     "int x; int f(void) { return __atomic_load_n(&x, 5); }" "f" isLoad (isBuffer false),
   shape "__atomic_compare_exchange_n is not a buffer form"
     "int x; _Bool f(int *e) { return __atomic_compare_exchange_n(&x, e, 1, 0, 5, 5); }" "f" isCas
     (isBuffer false),
   diag "an atomic short parameter conflicts with an unprototyped declaration (#159)"
     "int f(); int f(_Atomic short);" "decl.conflicting-types",
   knrIncoming "an old-style atomic parameter promotes to the atomic version of its base's promotion (#143)"
     "int g(x, y, z) _Atomic short x; _Atomic float y; _Atomic long z; { return x; }" "g"
     [.atomic (.int .int) 4 4, .atomic (.float .double) 8 8, .atomic (.int .long) 8 8],
   shape "a run-time order of a read-modify-write that is not lock-free reaches libatomic"
     "unsigned __int128 X; void f(int mo) { __atomic_fetch_add(&X, 1, mo); }" "f" casRuntimeOrders (fun _ => true),
   shape "an order with side effects is evaluated unsequenced with the object's address (a sum)"
     "int a[2], i; int o(void); int f(void) { return __atomic_fetch_add(&a[i++], 1, o()); }" "f"
     (· matches .comma (.mk (.conv .toVoid (.mk (.arith .add ..) ..) _ _ _) ..) _) (fun _ => true),
   shape "a va_arg order is evaluated (it has side effects)"
     "int x; int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); return __atomic_fetch_add(&x, 1, __builtin_va_arg(ap, int)); }" "f"
     (· matches .vaArg _) (fun _ => true),
   linkedAtomicLayout, linkedParamMetadata, linkedForwardTwoCompletions, linkedCompatibleNonTransitive,
   atomicVariantsCompatible,
   scaledAddressLoop,
   crossUnitAtomicCall,
   scaledFetchEmit,
   writeBackEmit,
   writeBackEmitOrder,
   syncValLiteralReread,
   writeBackEmitNames,
   writeBackEmitVM,
   shape "__c11_atomic_fetch_add on an atomic pointer scales by the pointee's size"
     "int arr[4]; _Atomic(int *) ap = arr; int *f(void) { return __c11_atomic_fetch_add(&ap, 1, 5); }" "f"
     isRMW (·.node matches .atomicRMW (.ptrAdd 4 false true) _ _ true .seqCst),
   shape "__c11_atomic_init is a relaxed store"
     "_Atomic int x; void f(void) { __c11_atomic_init(&x, 1); }" "f" isStore
     (·.node matches .atomicStore _ _ .relaxed _),
   shape "__c11_atomic_compare_exchange_weak is a weak compare-exchange"
     "_Atomic int x; _Bool f(int *e) { return __c11_atomic_compare_exchange_weak(&x, e, 2, 4, 2); }" "f" isCas
     (·.node matches .atomicCompareExchange _ _ _ true .acqRel .acquire _ _),
   diag "__c11_atomic_load needs a pointer to an _Atomic type"
     "int x; int f(void) { return __c11_atomic_load(&x, 5); }" "atomic.operand-type",
   shape "a memory order evaluated at run time is passed to libatomic"
     "int o(void); int x; int f(void) { return __atomic_load_n(&x, o()); }" "f" isCall
     (calls "__atomic_load"),
   shape "a generic load into a buffer of another type copies its bytes"
     "int value; unsigned char buf[sizeof(int)]; void f(void) { __atomic_load(&value, &buf, 0); }" "f"
     isCall (calls "__atomic_load"),
   shape "a generic store from a volatile buffer copies its bytes"
     "int value; volatile int vb; void f(void) { __atomic_store(&value, &vb, 0); }" "f"
     isCall (calls "__atomic_store"),
   shape "__atomic_load_n on a packed member calls libatomic"
     "struct __attribute__((packed)) P { char c; int i; } s; int f(void) { return __atomic_load_n(&s.i, 5); }"
     "f" isCall (calls "__atomic_load"),
   shape "__atomic_load_n on an object that is not lock-free calls libatomic"
     "unsigned __int128 big; unsigned __int128 f(void) { return __atomic_load_n(&big, 0); }" "f"
     isCall (calls "__atomic_load"),
   shape "__atomic_compare_exchange_n on an object that is not lock-free calls libatomic"
     "unsigned __int128 big; _Bool f(unsigned __int128 *e) { return __atomic_compare_exchange_n(&big, e, 1, 0, 5, 5); }"
     "f" isCall (calls "__atomic_compare_exchange"),
   shape "__atomic_is_lock_free with a size known at run time calls libatomic"
     "_Bool f(unsigned long n, void *p) { return __atomic_is_lock_free(n, p); }" "f"
     isCall (calls "__atomic_is_lock_free"),
   shape "a store to an object that is not lock-free evaluates its operands unsequenced"
     "_Atomic unsigned __int128 *dp(void); unsigned __int128 v(void); unsigned __int128 f(void) { return *dp() = v(); }"
     "f" (· matches .comma ..)
     callFirst,
   { name := "the atomic member check is linear in shared composites", run := pure <|
       let (_, ds) := elabSrc sharedComposites
       if ds.isEmpty then none else some s!"diagnostics: {ds.toList.map (·.message)}" },
   shape "an __auto_type initialiser sees the outer declaration of its name"
     "int x = 5; int f(void) { __auto_type x = x; return x; }" "f"
     (· matches .var (.global _ _)) (fun _ => true),
   { name := "nested __auto_type initialisers are elaborated once each", run := pure <|
       let (p, ds) := elabSrc nestedAutoType
       if !ds.isEmpty then some s!"diagnostics: {ds.toList.map (·.message)}"
       else match checkWellTyped Target.x86_64_linux p with
         | .error err => some s!"checker: {err}"
         | .ok () => none },
   shape "reading an _Atomic int is a seq_cst load of int"
     "_Atomic int x; int f(void) { return x; }" "f" isLoad fun x =>
       x.node matches .atomicLoad _ .seqCst _ && x.ty.ty == .int .int && x.cat == .rvalue,
   shape "assignment to an _Atomic int is a seq_cst store whose value is the int"
     "_Atomic int x; int f(void) { return x = 1; }" "f" isStore fun x =>
       x.node matches .atomicStore _ _ .seqCst _ && x.ty.ty == .int .int,
   shape "x += 2 is a read-modify-write giving the new value"
     "_Atomic long x; long f(void) { return x += 2; }" "f" isRMW fun x =>
       match x.node with
       | .atomicRMW (.arith .add (.signed 64) _ .usualArith .assign _) _ _ false .seqCst => true
       | _ => false,
   shape "x++ gives the old value"
     "_Atomic int x; int f(void) { return x++; }" "f" isRMW fun x =>
       x.node matches .atomicRMW (.arith .add ..) _ _ true .seqCst,
   shape "--p on an atomic pointer subtracts the element size"
     "int *_Atomic p; int *f(void) { return --p; }" "f" isRMW fun x =>
       x.node matches .atomicRMW (.ptrAdd 4 true false) _ _ false .seqCst,
   shape "a 3-byte atomic structure is read through __atomic_load"
     "struct S { char c[3]; }; _Atomic struct S s; struct S f(void) { return s; }" "f" isCall fun x =>
       match x.node with
       | .call fe args _ _ => (match fe.node with
           | .conv .functionDecay v _ _ _ => v.node == .var (.global "__atomic_load")
           | _ => false) && args.size == 4 && args[0]!.node == .intConst 3 && args[3]!.node == .intConst 5
       | _ => false,
   shape "__atomic_fetch_add on int computes in unsigned int"
     "int i; int f(void) { return __atomic_fetch_add(&i, 1, 0); }" "f" isRMW fun x =>
       match x.node with
       | .atomicRMW (.arith .add (.unsigned 32) ct .assign .assign _) _ v true .relaxed =>
         ct.ty == .int .uint && v.ty.ty == .int .uint
       | _ => false,
   shape "__atomic_add_fetch on a pointer adds bytes"
     "int *p; int *f(void) { return __atomic_add_fetch(&p, 4, 5); }" "f" isRMW fun x =>
       x.node matches .atomicRMW (.ptrAdd 1 false true) _ _ false .seqCst,
   shape "__sync_lock_test_and_set is an acquire exchange"
     "int i; int f(void) { return __sync_lock_test_and_set(&i, 1); }" "f" isXchg fun x =>
       x.node matches .atomicExchange _ _ .acquire _,
   shape "__atomic_compare_exchange_n keeps both orders"
     "int i, e; int f(void) { return __atomic_compare_exchange_n(&i, &e, 1, 1, 4, 2); }" "f" isCas fun x =>
       x.node matches .atomicCompareExchange _ _ _ true .acqRel .acquire _ _ && x.ty.ty == .int .bool,
   shape "__sync_val_compare_and_swap's expected value is a compound literal (an operand)"
     "long l; long f(void) { return __sync_val_compare_and_swap(&l, 1, 2); }" "f" isCas fun x =>
       match x.node with
       | .atomicCompareExchange _ ex _ false .seqCst .seqCst _ _ => (ex.node matches .compoundLit ..)
       | _ => false,
   shape "__sync_val_compare_and_swap writes the old value back on success too (#163)"
     "int *p; int *f(int *e, int *d) { return __sync_val_compare_and_swap(&p, e, d); }" "f" isCas
     (·.node matches .atomicCompareExchange _ _ _ false .seqCst .seqCst false true),
   shape "__sync_bool_compare_and_swap does not write back on success"
     "int *p; int f(int *e, int *d) { return __sync_bool_compare_and_swap(&p, e, d); }" "f" isCas
     (·.node matches .atomicCompareExchange _ _ _ false .seqCst .seqCst false false),
   check "_Atomic struct of 8 chars has alignment 8" (
     let (p, ds) := elabSrc "struct S { char c[8]; }; _Atomic struct S s;"
     ds.isEmpty && (p.globals[0]?.map (fun g => g.type.ty == .atomic (.composite 1) 8 8 && g.align == 8)).getD false),
   check "_Thread_local and tls_model are recorded" (
     let (p, ds) := elabSrc "__thread int t __attribute__((tls_model(\"initial-exec\")));"
     ds.isEmpty && (p.globals[0]?.map (fun g => g.threadLocal && g.tlsModel == some .initialExec)).getD false),
   check "tls_model on an object that is not thread-local is ignored, with a warning" (
     let (p, ds) := elabSrc "int t __attribute__((tls_model(\"initial-exec\")));"
     ds.any (·.id == "attr.ignored") && (p.globals[0]?.map (·.tlsModel.isNone)).getD false),
   diag "a load with a release order" "int i; int f(void) { return __atomic_load_n(&i, 3); }"
     "atomic.invalid-order",
   diag "a store with a consume order" "int i; void f(void) { __atomic_store_n(&i, 1, 1); }"
     "atomic.invalid-order",
   diag "the address of a thread-local object is not constant"
     "_Thread_local int t; int *p = &t;" "init.not-constant",
   diag "a block-scope _Thread_local object without static or extern"
     "void f(void) { _Thread_local int t; }" "decl.thread-local-block",
   diag "_Atomic applied to an array type" "typedef int A[2]; _Atomic A a;" "decl.atomic-array"]

/-! ## Checker cases -/

def aInt : QualType := ty (.atomic (.int .int) 4 4)
def caInt : QualType := .mk (.atomic (.int .int) 4 4) { const := true } none
/-- `struct S3 { char c[3]; }` -/
def s3 : Composite :=
  { tag := some "S3", isUnion := false, size := 3, align := 1, complete := true,
    hasFlexibleArray := false, packed := false,
    members := #[{ name := some "c", type := ty (.array (ty (.int .char)) (.fixed 3)), offset := 0 }] }

/-- `struct __attribute__((packed)) P { char c; int i; }` -/
def packedP : Composite :=
  { tag := some "P", isUnion := false, size := 5, align := 1, complete := true,
    hasFlexibleArray := false, packed := true,
    members := #[{ name := some "c", type := ty (.int .char), offset := 0, align := 1 },
                 { name := some "i", type := intT, offset := 1, align := 1 }] }

/-- `struct P { char c; int i; }` -/
def alignedP : Composite :=
  { tag := some "P", isUnion := false, size := 8, align := 4, complete := true,
    hasFlexibleArray := false, packed := false,
    members := #[{ name := some "c", type := ty (.int .char), offset := 0, align := 1 },
                 { name := some "i", type := intT, offset := 4, align := 4 }] }

/-- `int f(void) { return BODY; }` with the global `a` of type `at`. -/
def withA (at_ : QualType) (body : Expr) (retT : QualType := intT) (cs : Array Composite := #[]) : Program :=
  prog #[fn "f" (.mk retT [] false true) #[] #[] (some (.block #[] #[.ret (some body)]))]
    #[gvar "a" at_ none] cs

def ga (q : QualType := aInt) : Expr := lv (.var (.global "a")) q

def checkTests : List TestCase :=
  [reject "atomic load of a packed member"
     (withA (ty (.composite 0))
       (e (.atomicLoad (lv (.member (ga (ty (.composite 0))) 0 1) intT) .seqCst false) intT) intT #[packedP]),
   pass "atomic load of an aligned member"
     (withA (ty (.composite 0))
       (e (.atomicLoad (lv (.member (ga (ty (.composite 0))) 0 1) intT) .seqCst false) intT) intT
       #[alignedP]),
   pass "atomic load" (withA aInt (e (.atomicLoad (ga) .seqCst false) intT)),
   reject "plain read of an atomic object" (withA aInt (e (.conv .lvalue (ga) false false []) intT)),
   reject "plain read of an atomic object, typed atomic" (withA aInt (e (.conv .lvalue (ga) false false []) aInt)),
   reject "atomic load with a release order" (withA aInt (e (.atomicLoad (ga) .release false) intT)),
   reject "atomic load of the wrong type" (withA aInt (e (.atomicLoad (ga) .seqCst false) longT) longT),
   reject "atomic type with the wrong alignment"
     (withA (ty (.atomic (.int .int) 4 2)) (e (.atomicLoad (ga (ty (.atomic (.int .int) 4 2))) .seqCst false) intT)),
   reject "atomic type of an atomic type"
     (let q := ty (.atomic (.atomic (.int .int) 4 4) 4 4)
      withA q (e (.atomicLoad (ga q) .seqCst false) intT)),
   pass "atomic load of a plain int" (withA intT (e (.atomicLoad (ga intT) .acquire false) intT)),
   reject "atomic load of a 3-byte structure, which is not lock-free"
     (let q := ty (.atomic (.composite 0) 3 1)
      withA q (e (.atomicLoad (ga q) .seqCst false) (ty (.composite 0))) (ty (.composite 0)) #[s3]),
   pass "atomic store, valued" (withA aInt (e (.atomicStore (ga) (ic 1) .release false) intT)),
   reject "atomic store with an acquire order" (withA aInt (e (.atomicStore (ga) (ic 1) .acquire false) intT)),
   reject "atomic store to a const object" (withA caInt (e (.atomicStore (ga caInt) (ic 1) .seqCst false) intT)),
   reject "atomic store of a value of another type"
     (withA aInt (e (.atomicStore (ga) (ic 1 longT) .seqCst false) intT)),
   pass "atomic exchange" (withA aInt (e (.atomicExchange (ga) (ic 1) .acqRel false) intT)),
   pass "atomic add in unsigned int"
     (withA aInt (e (.atomicRMW (.arith .add (.unsigned 32) uintT .assign .assign) (ga) (ic 1 uintT) true .seqCst) intT)),
   reject "atomic add tagged at the wrong kind"
     (withA aInt (e (.atomicRMW (.arith .add (.signed 64) uintT .assign .assign) (ga) (ic 1 uintT) true .seqCst) intT)),
   reject "atomic pointer addition on an int"
     (withA aInt (e (.atomicRMW (.ptrAdd 1 false) (ga) (ic 1 longT) true .seqCst) intT)),
   pass "compare-exchange"
     (prog #[fn "f" (.mk intT [] false true) #[] #[var "x" intT]
       (some (.block #["x"] #[.ret (some (e (.conv .assign
         (e (.atomicCompareExchange (ga) (local_ "x" intT) (ic 2) false .seqCst .acquire false false) (ty (.int .bool))) false false [])
         intT))]))] #[gvar "a" aInt none]),
   reject "compare-exchange with a failure order stronger than the success order"
     (prog #[fn "f" (.mk intT [] false true) #[] #[var "x" intT]
       (some (.block #["x"] #[.ret (some (e (.conv .assign
         (e (.atomicCompareExchange (ga) (local_ "x" intT) (ic 2) false .relaxed .seqCst false false) (ty (.int .bool))) false false [])
         intT))]))] #[gvar "a" aInt none]),
   reject "compare-exchange with an acquire failure order after a consume success order"
     (prog #[fn "f" (.mk intT [] false true) #[] #[var "x" intT]
       (some (.block #["x"] #[.ret (some (e (.conv .assign
         (e (.atomicCompareExchange (ga) (local_ "x" intT) (ic 2) false .consume .acquire false false) (ty (.int .bool))) false false [])
         intT))]))] #[gvar "a" aInt none]),
   reject "a pointer to an atomic void"
     (withGlobals #[gvar "p" (ptr (ty (.atomic .void 4 4))) none]),
   reject "a pointer to an atomic int with the wrong alignment"
     (withGlobals #[gvar "p" (ptr (ty (.atomic (.int .int) 4 1))) none]),
   pass "an atomic right shift in the promoted type of the object"
     (withA aInt (e (.atomicRMW (.arith .shr (.signed 32) intT .assign .assign) (ga) (ic 1) false .seqCst) intT)),
   reject "an atomic right shift in another type than the promoted object's"
     (withA aInt (e (.atomicRMW (.arith .shr (.unsigned 32) uintT .assign .assign) (ga) (ic 1) false .seqCst) intT)),
   reject "compare-exchange with an rvalue expected value"
     (withA aInt (e (.conv .assign
       (e (.atomicCompareExchange (ga) (ic 1) (ic 2) false .seqCst .seqCst false false) (ty (.int .bool))) false false []) intT)),
   pass "fence" (prog #[fn "f" (.mk voidT [] false true) #[] #[]
     (some (.block #[] #[.expr (e (.atomicFence .seqCst) voidT), .ret none]))]),
   reject "fence of a non-void type" (prog #[fn "f" (.mk voidT [] false true) #[] #[]
     (some (.block #[] #[.expr (e (.atomicFence .seqCst) intT), .ret none]))]),
   reject "address of a thread-local object in a static initialiser"
     (withGlobals #[{ gvar "t" intT none with threadLocal := true },
       gvar "p" (ptr intT) (some (gi (.scalar (e (.addrOf (lv (.var (.global "t")) intT)) (ptr intT))) #[.addr "t" 0]))]),
   pass "thread-local object with a TLS model"
     (withGlobals #[{ gvar "t" intT none with threadLocal := true, tlsModel := some .localExec }]),
   reject "TLS model on an object that is not thread-local"
     (withGlobals #[{ gvar "t" intT none with tlsModel := some .localExec }])]

/-! ## The calls the lowering generates (#228) -/

def helperEnv : LeanCFrontend.Env := LeanCFrontend.Env.x86_64LinuxGlibc #[]

/-- A generic `__atomic_load` of a 24-byte structure, which the lowering
makes a call of the libatomic `__atomic_load`. -/
def load24 : String :=
  "struct S { long a, b, c; } x, out;\nvoid f(void) { __atomic_load(&x, &out, 5); }\n"

/-- A call of `__atomic_load` the program writes, through a declaration
with that assembler name. -/
def handLoad : String :=
  "typedef unsigned long size_t;\n" ++
  "extern void ld(size_t, void *, void *, int) __asm__(\"__atomic_load\");\n" ++
  "struct S { long a, b, c; } x, out;\nvoid g(void) { ld(sizeof x, &x, &out, 5); }\n"

/-- The helper sites of `src`, elaborated (and so checked), or none. -/
def sitesOf (src : String) : Option (Array (String × String × Nat)) :=
  match elaborate helperEnv src with
  | .ok e => some (e.program.helperSites.map fun s => (s.function, s.helper, s.loc.line))
  | .error _ => none

/-- `x` with the `generated` flag of its calls set to `g`, in the
expressions the tests have (calls, commas). -/
partial def setGeneratedE (g : Bool) : Expr → Expr
  | .mk (.call fn args ft _) t c l => .mk (.call (setGeneratedE g fn) (args.map (setGeneratedE g)) ft g) t c l
  | .mk (.comma a b) t c l => .mk (.comma (setGeneratedE g a) (setGeneratedE g b)) t c l
  | x => x

/-- `setGeneratedE` on the expression statements of blocks. -/
partial def setGeneratedS (g : Bool) : Stmt → Stmt
  | .expr x => .expr (setGeneratedE g x)
  | .block ls ss => .block ls (ss.map (setGeneratedS g))
  | s => s

/-- `p` with the `generated` flag of its calls set to `g` (`setGeneratedS`). -/
def setGenerated (g : Bool) (p : Program) : Program :=
  { p with functions := p.functions.map fun f =>
      { f with body := f.body.map fun b => { b with body := setGeneratedS g b.body } } }

/-- Every object in `j`, as its members, outermost first. -/
partial def jsonObjects (j : Json) : Array (Array (String × Json)) :=
  match j with
  | .obj fs => fs.foldl (fun acc (_, v) => acc ++ jsonObjects v) #[fs]
  | .arr xs => xs.foldl (fun acc v => acc ++ jsonObjects v) #[]
  | _ => #[]

def helperSiteTests : List TestCase :=
  let flagged (p : Program) : Nat := (JsonCodec.encodeString p).splitOn "\"generated\":true" |>.length |> (· - 1)
  [checkEq "a builtin __atomic_load of a 24-byte structure is one site"
     (sitesOf load24) (some #[("f", "__atomic_load", 2)]),
   checkEq "a call of __atomic_load written through an asm label is none" (sitesOf handLoad) (some #[]),
   checkEq "both in one unit: only the lowering's call"
     (sitesOf (handLoad ++ "void f(void) { __atomic_load(&x, &out, 5); }\n")) (some #[("f", "__atomic_load", 5)]),
   checkEq "every generic helper the lowering calls is a site; __atomic_is_lock_free is not"
     (sitesOf ("struct S { long a, b, c; } x, y, z;\n" ++
        "_Bool f(void) { __atomic_load(&x, &y, 5); __atomic_store(&x, &y, 5); __atomic_exchange(&x, &y, &z, 5);\n" ++
        "  return __atomic_compare_exchange(&x, &y, &z, 0, 5, 5) + __atomic_is_lock_free(sizeof x, &x); }\n")
      |>.map (·.map (·.2.1)))
     (some #["__atomic_load", "__atomic_store", "__atomic_exchange", "__atomic_compare_exchange"]),
   check "the sites' calls pass generatedCallOK; another helper or type fails it"
     (match elaborate helperEnv load24 with
      | .ok e =>
        let calls := (e.program.functions.toList.filterMap (·.body)).flatMap fun b =>
          foldS (fun acc x => match x.node with
            | .call fn _ ft true => acc ++ [(fn, ft)]
            | _ => acc) (fun acc _ => acc) [] b.body
        let sz := Target.x86_64_linux.sizeT
        calls.length == 1 && calls.all (fun (fn, ft) => generatedCallOK sz fn ft true) &&
          calls.all (fun (fn, ft) => generatedCallOK sz fn ft false) &&
          calls.all (fun (fn, _) => !generatedCallOK sz fn ((libatomicType sz "__atomic_exchange").getD default) true) &&
          calls.all (fun (_, ft) => !generatedCallOK sz (ic 0) ft true)
      | .error _ => false),
   check "the checker refuses the flag on a call of a function other than the helpers"
     (match elaborate helperEnv (handLoad.replace "__asm__(\"__atomic_load\")" "__asm__(\"my_load\")") with
      | .ok e => (Check.checkWellTyped Target.x86_64_linux e.program).toOption.isSome &&
          (Check.checkWellTyped Target.x86_64_linux (setGenerated true e.program)).toOption.isNone
      | .error _ => false),
   check "the JSON and typed-JSON encodings carry the flag exactly"
     (match elaborate helperEnv load24, typeSource helperEnv load24 with
      | .ok e, .ok t =>
        let p := e.program
        flagged p == 1 && flagged (setGenerated false p) == 0 &&
          JsonCodec.encodeString p != JsonCodec.encodeString (setGenerated false p) &&
          (JsonCodec.roundTrip p).toOption.isSome && (JsonCodec.roundTrip (setGenerated false p)).toOption.isSome &&
          ((TypedSource.JsonCodec.encodeString t.program).splitOn "\"generated\":true").length == 2 &&
          (TypedSource.JsonCodec.roundTrip t.program).toOption.isSome
      | _, _ => false),
   -- Codex review of #228: the inline definition under another name of a
   -- symbol keeps its body in `sharedFunctions`.
   checkEq "a site in a shared inline definition"
     (sitesOf ("struct S { long a, b, c; } x, out;\nvoid f(void) { }\n" ++
        "inline void g(void) __asm__(\"f\");\ninline void g(void) { __atomic_load(&x, &out, 5); }\n"))
     (some #[("f", "__atomic_load", 4)]),
   -- The linker renames a unit's internal symbol `__atomic_load` (a
   -- `static` function so named by an `asm` label, which the lowering
   -- calls) `__atomic_load@0`: the checker reads it as the helper.
   check "a generated call of a renamed internal helper passes the checker after linking"
     (let st := "typedef unsigned long size_t;\n" ++
        "static void my(size_t n, void *a, void *b, int o) __asm__(\"__atomic_load\");\n" ++
        "static void my(size_t n, void *a, void *b, int o) { (void)n; (void)a; (void)b; (void)o; }\n" ++
        "struct S { long a, b, c; } x, out;\nvoid f(void) { __atomic_load(&x, &out, 5); }\n"
      match elaborate helperEnv st, elaborate helperEnv "int main(void) { return 0; }\n" with
      | .ok a, .ok b =>
        (Check.checkWellTyped Target.x86_64_linux a.program).toOption.isSome &&
        match Link.link #[a.program, b.program] with
        | .ok l =>
          l.functions.any (·.symbol == "__atomic_load@0") &&
            (Check.checkWellTyped Target.x86_64_linux l).toOption.isSome &&
            l.helperSites.map (·.helper) == #["__atomic_load"]
        | .error _ => false
      | _, _ => false),
   check "the link names of the helpers"
     (generatedHelperOf? "__atomic_load@0" == some "__atomic_load" &&
      generatedHelperOf? "__atomic_store@12" == some "__atomic_store" &&
      generatedHelperOf? "__atomic_load@" == none && generatedHelperOf? "__atomic_load@x" == none &&
      generatedHelperOf? "__atomic_load_n" == none && generatedHelperOf? "__atomic_is_lock_free" == none),
   -- Through a pointer conversion, only a function declared without a
   -- prototype, as the lowering calls one (`externCall`).
   check "a generated call through a converted callee: only from an unprototyped declaration"
     (let sz := Target.x86_64_linux.sizeT
      let ht := (libatomicType sz "__atomic_load").getD default
      let callee (f : FunType) : Expr :=
        let fty : QualType := .ofType (.function f)
        e (.conv .pointerToPointer
            (e (.conv .functionDecay (lv (.var (.global "__atomic_load")) fty) false false []) (ptr fty))
            true false []) (ptr (.ofType (.function ht)))
      (libatomicType sz "__atomic_load").isSome &&
      generatedCallOK sz (callee (.mk voidT [] false false)) ht true &&
        !generatedCallOK sz (callee (.mk voidT [] false true)) ht true),
   check "the checker refuses a generated call through a prototyped declaration converted to the helper's type"
     (let src := "typedef unsigned long size_t;\n" ++
        "extern void ld(void) __asm__(\"__atomic_load\");\n" ++
        "struct S { long a, b, c; } x, out;\n" ++
        "void g(void) { ((void (*)(size_t, void *, void *, int))ld)(sizeof x, &x, &out, 5); }\n"
      match elaborate helperEnv src with
      | .ok e =>
        (Check.checkWellTyped Target.x86_64_linux e.program).toOption.isSome &&
          (Check.checkWellTyped Target.x86_64_linux (setGenerated true e.program)).toOption.isNone
      | .error _ => false),
   -- Milestone 18 phase 3 (#280): typing records an atomic builtin as a
   -- `builtinCall` whose lowering is its expansion, which has the
   -- generated call; a libc builtin's lowering (`libCall`) makes none.
   check "the typed tree's builtinCall of __atomic_load expands to the generated call"
     (match typeSource helperEnv load24 with
      | .ok t =>
        match Json.parse (TypedSource.JsonCodec.encodeString t.program) with
        | .ok j =>
          let calls := jsonObjects j |>.filter fun fs =>
            fs.any (· == ("kind", .str "builtinCall")) && fs.any (· == ("name", .str "__atomic_load"))
          calls.size == 1 && calls.all fun fs =>
            ((Json.obj fs).render.splitOn "\"generated\":true").length == 2
        | .error _ => false
      | .error _ => false),
   checkEq "a libc builtin whose declaration is named __atomic_load by an asm label is no site"
     (match elaborate helperEnv ("typedef unsigned long size_t;\n" ++
        "void *memmove(void *, const void *, size_t) __asm__(\"__atomic_load\");\n" ++
        "char a[4], b[4];\nvoid f(void) { __builtin_memmove(a, b, 4); }\n") with
      | .ok e =>
        let callees := (e.program.functions.toList.filterMap (·.body)).flatMap fun b =>
          foldS (fun acc x => match x.node with
            | .call fn _ _ g => acc ++ [(fn.directCallee?, g)]
            | _ => acc) (fun acc _ => acc) [] b.body
        some (e.program.helperSites.size, callees)
      | .error _ => none)
     (some (0, [(some "__atomic_load", false)])),
   check "--emit=c erases the flag: its output elaborates to no sites"
     (match elaborate helperEnv load24 with
      | .ok e =>
        let out := Emit.emitC Target.x86_64_linux Dialect.default e.program
        e.program.helperSites.size == 1 &&
          (match elaborate helperEnv out with
           | .ok e' => e'.program.helperSites.isEmpty
           | .error _ => false)
      | .error _ => false)]

def suites : List (String × List TestCase) :=
  [("atomic elaboration", elabTests), ("atomic checker", checkTests),
   ("generated libatomic calls", helperSiteTests)]

end LeanCFrontendTests.AtomicTests
