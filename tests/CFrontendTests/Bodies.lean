/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import CFrontendTests.Harness
import CFrontend

/-! Unit tests on the elaborated AST of function bodies and initialisers,
for properties that the summary and data dumps do not show. The sources
are already preprocessed. -/

namespace CFrontendTests.BodyTests

open CFrontend CFrontend.Ast

/-- Parse and elaborate `src` in dialect `std` (gnu17 by default). -/
def elabC (src : String) (std : String := "gnu17") (tg : Target := Target.x86_64_linux) :
    Program × Array Diagnostic :=
  let opts : Options := { dialect := (Dialect.parse? std).getD Dialect.default, target := tg }
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "t.c" src
  let (p, ds2) := Elab.elaborate opts sys tu
  (p, ds ++ ds2)

def errorIds (ds : Array Diagnostic) : List String :=
  (ds.filter (·.severity == .error)).toList.map (·.id)

def body? (p : Program) (fn : String) : Option Stmt :=
  (p.functions.find? (·.name == fn)).bind (·.body) |>.map (·.body)

mutual
/-- Every expression node in an expression, outermost first. -/
partial def exprNodes (e : Expr) : Array Expr :=
  #[e] ++ match e.node with
  | .conv _ x | .unary _ _ x | .logNot x | .deref x | .addrOf x | .member x _ _
  | .bitField x _ _ | .vaArg x | .incDec _ _ x _ _ | .ptrIncDec _ _ x _ => exprNodes x
  | .arith _ _ a b | .cmp _ _ a b | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b
  | .logOr a b | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _
  | .ptrCompoundAssign a b _ _ => exprNodes a ++ exprNodes b
  | .cond c a b => exprNodes c ++ exprNodes a ++ exprNodes b
  | .call f args _ => exprNodes f ++ args.flatMap exprNodes
  | .builtin _ args => args.flatMap exprNodes
  | .compoundLit _ steps => steps.flatMap stepNodes
  | .stmtExpr _ body v => body.flatMap stmtNodes ++ (v.map exprNodes).getD #[]
  | _ => #[]

partial def stepNodes : InitStep → Array Expr
  | .store _ v => exprNodes v
  | _ => #[]

/-- Every expression node in a statement. -/
partial def stmtNodes : Stmt → Array Expr
  | .expr e => exprNodes e
  | .init _ steps => steps.flatMap stepNodes
  | .block _ body => body.flatMap stmtNodes
  | .ite c t e => exprNodes c ++ stmtNodes t ++ stmtNodes e
  | .while c b | .doWhile b c => exprNodes c ++ stmtNodes b
  | .for c s b => (c.map exprNodes).getD #[] ++ (s.map exprNodes).getD #[] ++ stmtNodes b
  | .switch e b => exprNodes e ++ stmtNodes b
  | .case _ _ s | .default s | .label _ s => stmtNodes s
  | .ret e => (e.map exprNodes).getD #[]
  | _ => #[]
end

/-- Every statement in a statement, outermost first. -/
partial def stmts (s : Stmt) : Array Stmt :=
  #[s] ++ match s with
  | .block _ body => body.flatMap stmts
  | .ite _ t e => stmts t ++ stmts e
  | .while _ b | .doWhile b _ | .for _ _ b | .switch _ b | .case _ _ b | .default b | .label _ b => stmts b
  | _ => #[]

def nodesOf (p : Program) (fn : String) : Array Expr :=
  ((body? p fn).map stmtNodes).getD #[]

def count (xs : Array α) (f : α → Bool) : Nat := (xs.filter f).size

def isIncDec (e : Expr) : Bool := e.node matches .incDec ..
def isCall (e : Expr) : Bool := e.node matches .call ..

/-- The init steps of the automatic object declared as `name`. -/
def initOf (p : Program) (fn name : String) : Array InitStep := Id.run do
  let some b := body? p fn | return #[]
  for s in stmts b do
    if let .init n steps := s then
      if n == name then return steps
  return #[]

def assigns : Option InitStep → Bool
  | some (.store _ v) => (v.node matches .assign ..)
  | _ => false

def rangeTests : List TestCase :=
  let (p1, d1) := elabC "int i; void f(void) { int a[3] = {[0 ... 2] = ++i}; }"
  let (p2, d2) := elabC "int i; void f(void) { int a[3] = {[0 ... 2] = ++i, [0] = 9}; }"
  let (p3, d3) := elabC "int g(void); struct P { int x, y; }; void f(void) { struct P a[4] = {[1 ... 3] = { g(), 2 }}; }"
  let (p4, _) := elabC "int i; void f(void) { int a[3] = {[0 ... 2] = ++i, [0 ... 2] = 0}; }"
  [checkEq "range: no errors" (errorIds d1) [],
   checkEq "range: ++i evaluated once" (count (nodesOf p1 "f") isIncDec) 1,
   checkEq "range: three stores" (count (initOf p1 "f" "a") (· matches .store ..)) 3,
   checkEq "range with override: no errors" (errorIds d2) [],
   checkEq "range with override: ++i evaluated once" (count (nodesOf p2 "f") isIncDec) 1,
   -- Element 0 is overridden, so element 1 evaluates the shared value.
   check "range with override: element 1 assigns the temporary" (assigns (initOf p2 "f" "a")[1]?),
   checkEq "range of structs: no errors" (errorIds d3) [],
   checkEq "range of structs: g() called once" (count (nodesOf p3 "f") isCall) 1,
   -- Every element overridden: the shared value is not evaluated (6.7.9p19).
   checkEq "range wholly overridden: ++i not evaluated" (count (nodesOf p4 "f") isIncDec) 0]

def compoundTests : List TestCase :=
  let (p, d) := elabC "struct S { unsigned b : 3; } s; void f(void) { int i = -3; i /= s.b; }"
  let kinds := (nodesOf p "f").filterMap fun e => match e.node with
    | .compoundAssign _ k _ _ _ _ _ => some k
    | _ => none
  [checkEq "compound with bit-field: no errors" (errorIds d) [],
   -- `s.b` promotes to int, so the division is signed.
   checkEq "compound with bit-field: signed division" kinds #[.signed 32]]

def caseRangeTests : List TestCase :=
  let (p, d) := elabC "int f(void) { switch (1) { case 1: case 4 ... 3: return 12; } return 0; }"
  let rets := ((body? p "f").map stmts).getD #[] |>.filter (· matches .ret _)
  [checkEq "empty case range: no errors" (errorIds d) [],
   checkEq "empty case range keeps its statement" rets.size 2]

def stmtExprTests : List TestCase :=
  let (_, d1) := elabC "int x; int *f(void) { return &({ x; }); } void g(void) { ({ x; }) = 3; }"
  let (_, d2) := elabC "int x; void f(void) { int *p = &({ x; x; }); }"
  let (_, d3) := elabC "void f(void) { register int r; int *p = &({ r; }); }"
  let (_, d4) := elabC "int a[3]; void f(void) { int (*p)[3] = &({ a; }); }"
  [checkEq "statement expression lvalue" (errorIds d1) [],
   checkEq "statement expression with two statements is an rvalue" (errorIds d2) ["expr.not-lvalue"],
   checkEq "register through a statement expression" (errorIds d3) ["expr.register-address"],
   checkEq "an array in a statement expression decays" (errorIds d4) ["expr.not-lvalue"]]

def boundTests : List TestCase :=
  let (p, d) := elabC "void f(void) { int a[][2] = {1, 2, 3, 4}; int b[][2] = {[1][0] = 1, 2, 3}; }"
  let fb := (p.functions.find? (·.name == "f")).bind (·.body)
  let ty (n : String) := ((fb.map (·.locals)).getD #[]).find? (·.source == n) |>.map (·.type.ty)
  let arr (n m : Nat) : CType := .array (.mk (.array (.ofType (.int .int)) (.fixed m)) {} none) (.fixed n)
  [checkEq "automatic bound: no errors" (errorIds d) [],
   checkEq "automatic bound from brace elision" (ty "a") (some (arr 2 2)),
   checkEq "automatic bound after a nested designator" (ty "b") (some (arr 3 2))]

def funcTests : List TestCase :=
  let (p, d) := elabC "const char *f(void) { const char *a = __func__; return a == __func__ ? __func__ : 0; }"
  [checkEq "__func__: no errors" (errorIds d) [],
   checkEq "__func__ is one object" p.strings.size 1]

def symbolTests : List TestCase :=
  let (p, d) := elabC "extern int g; int *p = &g; int f(void); int h(void) { return f() + g; }\nextern int g __asm__(\"renamed\"); int f(void) __asm__(\"ff\");"
  let refs := (nodesOf p "h").filterMap fun e => match e.node with
    | .var (.global s) => some s
    | _ => none
  let flat := ((p.globals.find? (·.name == "p")).bind (·.init)).map (·.flat)
  let (q, dq) := elabC "int g __asm__(\".str.0\") = 1; char *p = \"x\"; char *r = \"y\"; int h __asm__(\".str.3\") = 2;"
  let syms := q.globals.map (·.symbol) ++ q.strings.map (·.symbol)
  let addrs := q.globals.filterMap fun g => g.init.bind fun i => i.flat.findSome? fun
    | .addr s _ => some s
    | _ => none
  [checkEq "asm rename: no errors" (errorIds d) [],
   checkEq "asm rename: earlier static reference" flat (some #[.addr "renamed" 0]),
   checkEq "asm rename: earlier body references" refs #["ff", "renamed"],
   checkEq "generated symbols: no errors" (errorIds dq) [],
   check "generated symbols do not collide with assembler names"
     (syms.toList.eraseDups.length == syms.size),
   check "string relocations name the strings"
     (addrs.all fun a => q.strings.any (·.symbol == a))]

def warningIds (ds : Array Diagnostic) : List String :=
  (ds.filter (·.severity == .warning)).toList.map (·.id)

def miscTests : List TestCase :=
  let va := "void f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, 0); __builtin_va_end(ap); }"
  let (_, d23) := elabC va "c23"
  let (_, d17) := elabC va "gnu17"
  let (_, dc) := elabC "void f(int *p) { (void)(1 ? p : (void)0); (void)(1 ? (void)0 : p); }"
  [checkEq "C23 va_start ignores its second argument" (warningIds d23 ++ errorIds d23) [],
   checkEq "va_start before C23 names the last parameter" (warningIds d17) ["expr.va-start-last"],
   checkEq "GNU conditional with a pointer and a void operand" (errorIds dc) []]

/-- `va_list` operands, on each target: the source operand has the
target's `va_list` type and is elaborated once; on AArch64, where it is a
structure, each operand node is the address of an lvalue, an rvalue being
held in a fresh automatic object. -/
def vaListTests : List TestCase :=
  let a64 := Target.aarch64_linux
  -- A function cannot return the x86-64 `va_list`, an array.
  let pre (tg : Target) := "typedef __builtin_va_list va_list; " ++
    if tg.name == "aarch64-linux" then "va_list get(void); " else ""
  let ok (tg : Target) (src : String) := errorIds (elabC (pre tg ++ src) "gnu17" tg).2
  let ptrArg := "int f(va_list *p) { return __builtin_va_arg(p, int); }"
  let derefArg := "int f(va_list *p) { return __builtin_va_arg(*p, int); }"
  let (pc, dc) := elabC (pre a64 ++ "void f(va_list ap) { __builtin_va_copy(ap, get()); }") "gnu17" a64
  -- Every va_list operand (of va_copy here) is the address of an lvalue.
  let operands := (nodesOf pc "f").filterMap fun e => match e.node with
    | .builtin .vaCopy args => some args
    | _ => none
  let addrOfLvalue (x : Expr) := match x.node with
    | .addrOf y => y.cat == .lvalue
    | _ => false
  let once := "int f(va_list ap) { return __builtin_va_arg(({ static int s; ap; }), int); }"
  let statics (tg : Target) := ((elabC (pre tg ++ once) "gnu17" tg).1.globals.filter
    fun g => g.name.startsWith "s").size
  [checkEq "aarch64: va_arg of a va_list * is rejected" (ok a64 ptrArg) ["expr.va-list"],
   checkEq "aarch64: va_arg of *p" (ok a64 derefArg) [],
   checkEq "x86-64: va_arg of a va_list * is rejected" (ok .x86_64_linux ptrArg) ["expr.va-list"],
   checkEq "x86-64: va_arg of *p" (ok .x86_64_linux derefArg) [],
   checkEq "aarch64: va_copy from a call: no errors" (errorIds dc) [],
   checkEq "aarch64: va_copy operands are addresses of lvalues"
     (operands.map (·.all addrOfLvalue)) #[true],
   checkEq "aarch64: va_arg of a call" (ok a64 "int f(void) { return __builtin_va_arg(get(), int); }") [],
   checkEq "aarch64: va_end of a call is rejected"
     (ok a64 "void f(void) { __builtin_va_end(get()); }") ["expr.va-list-rvalue"],
   checkEq "aarch64: va_copy to a call is rejected"
     (ok a64 "void f(va_list ap) { __builtin_va_copy(get(), ap); }") ["expr.va-list-rvalue"],
   checkEq "aarch64: a va_list operand is elaborated once" (statics a64) 1,
   checkEq "x86-64: a va_list operand is elaborated once" (statics .x86_64_linux) 1]

/-- Sparse array initialisers: the resolved tree and the steps follow the
supplied elements, and the typed form has a resource limit. -/
def sparseTests : List TestCase :=
  let (p, d) := elabC "int big[1 << 20] = { [5] = 1, [1000000] = 2 };"
  let flat := ((p.globals.find? (·.name == "big")).bind (·.init)).map (·.flat)
  let (_, dl) := elabC "char huge[1L << 40] = { [5] = 1 };"
  let (_, dz) := elabC "char huge[1L << 40];"
  let (pa, da) := elabC "void f(void) { int a[8] = { [6] = 1, [2 ... 3] = 2, [3] = 3 }; }"
  let steps := initOf pa "f" "a"
  let values := steps.filterMap fun
    | .store _ v => match v.node with
      | .intConst k => some k
      | _ => none
    | _ => none
  [checkEq "sparse static: no errors" (errorIds d) [],
   checkEq "sparse static: zero runs" flat
     (some #[.zeros 20, .int 4 1, .zeros (4 * 999994), .int 4 2, .zeros (4 * 48575)]),
   checkEq "a huge initialised array is a resource limit" (errorIds dl) ["unsupported.init-size"],
   checkEq "a huge uninitialised array is fine" (errorIds dz) [],
   checkEq "sparse automatic: no errors" (errorIds da) [],
   checkEq "sparse automatic: one step per element" steps.size 8,
   checkEq "sparse automatic: the values in order" values #[2, 3, 1]]

def suites : List (String × List TestCase) :=
  [("GNU range initialisers", rangeTests), ("compound assignment", compoundTests),
   ("case ranges", caseRangeTests), ("statement expressions", stmtExprTests),
   ("array bounds from initialisers", boundTests), ("__func__", funcTests),
   ("symbols", symbolTests), ("miscellaneous", miscTests), ("sparse initialisers", sparseTests),
   ("va_list operands", vaListTests)]

end CFrontendTests.BodyTests
