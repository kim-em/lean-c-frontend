/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Harness
import LeanCFrontend

/-! Unit tests on the elaborated AST of function bodies and initialisers,
for properties that the summary and data dumps do not show. The sources
are already preprocessed. -/

namespace LeanCFrontendTests.BodyTests

open LeanCFrontend LeanCFrontend.Ast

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
  | .conv _ x _ _ _ | .unary _ _ x | .logNot x | .deref x _ | .addrOf x | .member x _ _
  | .bitField x _ _ | .vaArg x | .incDec _ _ x _ _ _ | .ptrIncDec _ _ x _ => exprNodes x
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b
  | .logOr a b | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _
  | .ptrCompoundAssign a b _ _ | .intPtrAddAssign a b _ _ | .vmPtrIncDec _ _ a b
  | .vlaBoundExpr _ a b => exprNodes a ++ exprNodes b
  | .cond c a b | .vmPtrAdd c a b _ | .vmPtrDiff c a b | .vmPtrCompoundAssign c a b _ =>
    exprNodes c ++ exprNodes a ++ exprNodes b
  | .call f args _ _ => exprNodes f ++ args.flatMap exprNodes
  | .builtin _ args _ _ => args.flatMap exprNodes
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
  | .for c s b _ => (c.map exprNodes).getD #[] ++ (s.map exprNodes).getD #[] ++ stmtNodes b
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
  | .while _ b | .doWhile b _ | .for _ _ b _ | .switch _ b | .case _ _ b | .default b | .label _ b => stmts b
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
   -- Element 0 is overridden, so element 1, the first step (list order:
   -- the range's elements, then `[0] = 9`), evaluates the shared value.
   check "range with override: element 1 assigns the temporary" (assigns (initOf p2 "f" "a")[0]?),
   checkEq "range of structs: no errors" (errorIds d3) [],
   checkEq "range of structs: g() called once" (count (nodesOf p3 "f") isCall) 1,
   -- Every element overridden: the shared value is not evaluated (6.7.9p19).
   checkEq "range wholly overridden: ++i not evaluated" (count (nodesOf p4 "f") isIncDec) 0]

def compoundTests : List TestCase :=
  let (p, d) := elabC "struct S { unsigned b : 3; } s; void f(void) { int i = -3; i /= s.b; }"
  let kinds := (nodesOf p "f").filterMap fun e => match e.node with
    | .compoundAssign _ k _ _ _ _ _ _ => some k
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
   checkEq "an array in a statement expression decays" (errorIds d4) ["expr.not-lvalue"]] ++
  -- A void final expression of a statement expression with a VLA is an
  -- expression statement before the `vlaFree`, with no result temporary
  -- (#173).
  let src := "typedef void V; void g(int *p) { p[0] = 7; }\n" ++
    "int f(int n) { int r = 0; ({ int a[n]; a[0] = 42; (void)(r = a[0]); }); " ++
    "({ int a[n]; (const void)(r += 1); }); ({ int a[n]; (V)(r += 1); }); " ++
    "({ int a[n]; g(a); }); ({ int a[n]; r ? (void)0 : (void)1; }); " ++
    "({ int a[n]; r++, (void)0; }); ({ int a[n]; ({ int b[n]; (void)(r += 1); }); }); " ++
    "({ int a[n]; L: (void)(r += 1); }); return r; }"
  let (pv, dv) := elabC src
  let locals := (((pv.functions.find? (·.name == "f")).bind (·.body)).map (·.locals)).getD #[]
  let ses := (nodesOf pv "f").filter (·.node matches .stmtExpr ..)
  [checkEq "void statement expression with a VLA: no errors" (errorIds dv) [],
   checkEq "void statement expression with a VLA: no void local"
     (locals.filter (·.type.ty.isVoid) |>.map (·.name)) #[],
   checkEq "void statement expressions with a VLA: all found" ses.size 9,
   check "void statement expression with a VLA has no value"
     (ses.all fun e => match e.node with
       | .stmtExpr _ body v => v.isNone && (body.back? matches some (.vlaFree _))
       | _ => false),
   -- The final expression is kept, as the expression statement just before
   -- the `vlaFree`, so that it is evaluated while the arrays live: each
   -- has its effect (an assignment, call or increment), or is the
   -- conditional.
   check "void statement expression with a VLA: final expression before the vlaFree"
     (ses.all fun e => match e.node with
       | .stmtExpr _ body _ =>
         body.size ≥ 2 && match body[body.size - 2]! with
           | .expr x => x.ty.ty.isVoid && (exprNodes x).any fun n => match n.node with
             | .assign .. | .compoundAssign .. | .call .. | .incDec .. | .cond .. => true
             | _ => false
           | _ => false
       | _ => false)]

/-- The items after the value of a statement expression with a variable
length array (null statements, pragmas, static assertions: its value is
the last other item, as in GCC) are after the statements that compute
it in `--emit=c` (#392, Codex review of the commit
that placed them). -/
def stmtExprTrailTests : List TestCase :=
  let src := "void g(int *a);\n" ++
    "int f(int n) { int r = 0; ({ int a[n]; g(a);\n#pragma GCC diagnostic push\n}); " ++
    "int q = ({ int a[n]; a[0] = r; a[0] + 1;\n#pragma GCC diagnostic pop\n; }); return q; }"
  let (p, d) := elabC src
  let o := Emit.emitC Target.x86_64_linux Dialect.default p
  let has (s : String) : Bool := (o.splitOn s).length > 1
  -- (tests/emitc/progs/stmt_expr_trailing_pragma.c checks that the output
  -- is a fixed point.)
  [checkEq "trailing items of a statement expression with a VLA: no errors" (errorIds d) [],
   check "a trailing pragma after the final void call" (has "g(a); _Pragma(\"lean_cfront inert GCC diagnostic push\")"),
   check "a trailing pragma after the store to the value temporary"
     (has "+ 1); _Pragma(\"lean_cfront inert GCC diagnostic pop\") ; __stmt_expr_value_")]

/-- A call's argument for a parameter of an enumerated type that a later
argument completes is converted after it, as in GCC (#176). -/
def enumArgTests : List TestCase :=
  let (_, d1) := elabC
    "int f(void) { enum E; int g(enum E, int); return g(1, sizeof(enum E { A })); }"
  let (_, d2) := elabC
    "int f(void) { enum E; int g(int, enum E); return g(sizeof(enum E { A }), A); }"
  let (_, d3) := elabC
    "int f(void) { enum E; int g(enum E, int); return g(1, sizeof(enum E *)); }"
  [checkEq "argument for an enum completed by a later argument" (errorIds d1) [],
   checkEq "argument for an enum completed by an earlier argument" (errorIds d2) [],
   checkEq "argument for an enum still incomplete after the arguments" (errorIds d3)
     ["conv.incomplete"]]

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
    | .var (.global s _) => some s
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
  let va := "void f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, 1); __builtin_va_end(ap); }"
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
    | .builtin .vaCopy args _ _ => some args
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
   -- In list order: `[6] = 1`, then the range's element 2, then `[3] = 3`.
   checkEq "sparse automatic: the values in order" values #[1, 2, 3]]

/-- `src` elaborates in `std` without errors, and the checker accepts the
program. -/
def checked (name src : String) (std : String := "gnu17") : TestCase :=
  { name, run := pure <|
      let (p, ds) := elabC src std
      match errorIds ds with
      | [] => match Check.checkWellTyped Target.x86_64_linux p with
        | .ok () => none
        | .error e => some s!"the checker rejects it: {e}"
      | es => some s!"elaboration errors {es}" }

/-- Bit-fields promote by width (6.3.1.1p2, as GCC). -/
def bitFieldTests : List TestCase :=
  [checked "a bit-field of an rvalue structure in arithmetic"
     "struct B { unsigned x : 3; }; struct B make(void); int f(void) { return make().x + 1; }",
   checked "a bit-field of an rvalue structure as a variadic argument"
     "struct B { unsigned x : 3; }; struct B make(void); void v(int, ...); void f(void) { v(1, make().x); }",
   checked "a bit-field as a variadic argument and in comparisons"
     "struct B { unsigned x : 3; unsigned long w : 32; } b; void v(int, ...);
      int f(void) { v(1, b.x, b.w); return (b.x < -1) + (b.w < 1u) + (1 << b.x) + -b.x + b.x * 2u; }",
   checked "compound shifts compute in the promoted left operand's type"
     "struct B { unsigned a : 3; } b; char c; unsigned short s; long l; int x;
      void f(void) { c <<= 1; s >>= 2L; b.a <<= 1u; l >>= 1; x >>= 1u; x <<= b.a; }"]

/-- C23 named constants (`constexpr`) in integer constant expressions. -/
def constexprTests : List TestCase :=
  [checked "a local constexpr int as a null pointer constant"
     "int *f(void) { constexpr int z = 0; return z; }" "c23",
   checked "a file-scope constexpr int as an array index in an address constant"
     "int a[4]; constexpr int one = 1; int *p = &a[one];" "c23",
   checked "a constexpr structure member as an array index in an address constant"
     "int a[4]; struct S { int k; }; constexpr struct S cs = { 2 }; int *p = &a[cs.k];" "c23",
   checked "a constexpr int in a static local's address constant"
     "int a[4]; int g(void) { constexpr int w = 3; static int *q = &a[w]; return *q; }" "c23",
   checked "a file-scope constexpr int 0 as a null pointer constant"
     "constexpr int zero = 0; int *n = zero;" "c23",
   checked "a nullptr_t object initialised by a conditional"
     "typeof(nullptr) y = 1 ? nullptr : nullptr;" "c23",
   checked "a nullptr_t object initialised from a constexpr one"
     "constexpr typeof(nullptr) cn = nullptr; typeof(nullptr) y = cn;" "c23",
   checked "nullptr == nullptr and nullptr != nullptr"
     "int f(void) { return (nullptr == nullptr) + (nullptr != nullptr); }" "c23",
   checked "a nullptr_t object initialised by a cast of 0"
     "typeof(nullptr) y = (typeof(nullptr))0;" "c23"]

/-- The return expression of the function `fn`'s first `return`. -/
def returned? (p : Program) (fn : String) : Option Expr :=
  ((body? p fn).map stmts).getD #[] |>.findSome? fun
    | .ret (some e) => some e
    | _ => none

/-- `__builtin_expect (e, c)` with a hint that has side effects, on each
target (#538): GCC for x86-64 evaluates the hint first, then the value,
`({ (void) c; e; })`; GCC for AArch64 the value first, into a temporary
the statement expression lists, `({ long t; t = e; (void) c; t; })`, but
reads an automatic object of the value at the call, or not, as the
function takes its address, so that a hint that writes one is refused
there. -/
def expectOrderTests : List TestCase :=
  let a64 := Target.aarch64_linux
  let pre := "long k, g; long mark(long x); "
  let src := pre ++ "long f(void) { return __builtin_expect(mark(g), mark(k)); }"
  -- The statements of the statement expression `f` returns.
  let kind (s : Stmt) : String := match s with
    | .init n _ => s!"init {n}"
    | .expr x => if (x.node matches .conv .toVoid ..) then "void" else "expr"
    | _ => "other"
  let readsLocal (v : Expr) : Bool := match v.node with
    | .conv .lvalue x _ _ _ => (x.node matches .var (.local _))
    | _ => false
  let stmts (tg : Target) : Option (Array String × Array String × Bool) :=
    match returned? (elabC src "gnu17" tg).1 "f" with
    | some e => match e.node with
      | .stmtExpr ls ss (some v) => some (ls, ss.map kind, readsLocal v)
      | _ => none
    | none => none
  let ok (tg : Target) (body : String) := errorIds (elabC (pre ++ body) "gnu17" tg).2
  let local_ := "long f(void) { long w = 7; return __builtin_expect(w, (w = 9, 1L)); }"
  let refused := ["unsupported.builtin-expect"]
  [checkEq "x86-64: the hint, then the value" (stmts .x86_64_linux) (some (#[], #["void"], false)),
   checkEq "aarch64: the value into a temporary, then the hint"
     (stmts a64) (some (#["__stmt_expr_value.0"], #["init __stmt_expr_value.0", "void"], true)),
   checkEq "aarch64: a hint that writes the automatic object of the value is refused"
     (ok a64 local_) refused,
   checkEq "aarch64: also through an assignment and a comma"
     (ok a64 "long f(void) { long w = 7; return __builtin_expect((g, w = 3), w++); }") refused,
   checkEq "aarch64: also through a cast GCC folds away (Codex review)"
     (ok a64 "long f(void) { long w = 7; return __builtin_expect((unsigned long)w, ({ w = 20; 1L; })); }")
     refused,
   checkEq "aarch64: also a hint that takes its address"
     (ok a64 "long *p; long f(void) { long w = 7; return __builtin_expect(w, (p = &w, 1L)); }") refused,
   checkEq "aarch64: also a parameter"
     (ok a64 "long f(long long w) { return __builtin_expect(w, w--); }") refused,
   checkEq "x86-64: a hint that writes the automatic object of the value is accepted"
     (ok .x86_64_linux local_) [],
   checkEq "aarch64: a hint that does not write the automatic object of the value is accepted (Codex review)"
     (ok a64 "long f(long w) { return __builtin_expect(w, k++) + __builtin_expect((g, w = 3), k++); }") [],
   checkEq "aarch64: a hint that only reads it is accepted"
     (ok a64 "long f(long w) { return __builtin_expect(w, k += w); }") [],
   checkEq "aarch64: a hint that writes a static object of the value is accepted"
     (ok a64 "long f(void) { return __builtin_expect(g, g++); }") [],
   checkEq "aarch64: a hint that writes a volatile automatic object of the value is accepted"
     (ok a64 "long f(void) { volatile long w = 7; return __builtin_expect(w, w++); }") [],
   checkEq "aarch64: without side effects in the hint, the value of an automatic object is accepted"
     (ok a64 "long f(void) { long w = 7; return __builtin_expect(w++, 1); }") []]

/-- Reads of `constexpr` bit-field members are constants of GCC's types of
the fields (the declared type, a standard type of the field's width, or
`IntKind.bits`), so the integer constant expressions that contain them are
in the fragment the constant-folding theorem covers (`Check.iceVal`). -/
def constexprBitFieldTests : List TestCase :=
  let src := "struct S { unsigned long x : 40; long h : 16; int g : 5; long y : 33; };
    constexpr struct S cs = { 0xffffffffff, -2, 3, -1 };
    int f(void) { return cs.x + 1 == 0; }
    int g(void) { return (cs.h + cs.g) * 10 + (cs.y + 1 == 0); }
    unsigned long h(void) { return sizeof ((0, cs.h)); }"
  let (p, ds) := elabC src "c23"
  let ok := errorIds ds == []
  let noReads (fn : String) := count (nodesOf p fn) (·.node matches .bitField ..) == 0
  let consts := (nodesOf p "f" ++ nodesOf p "g").filterMap fun e =>
    match e.node with
    | .intConst v => some (v, e.ty.ty)
    | _ => none
  [check "constexpr bit-field reads elaborate and check" (ok && (Check.checkWellTyped Target.x86_64_linux p matches .ok ())),
   check "constexpr bit-field reads leave no bit-field read" (noReads "f" && noReads "g"),
   check "a 40-bit constexpr field read wraps at its width in an ICE"
     ((returned? p "f").bind (Check.iceVal Target.x86_64_linux p) == some 1),
   check "narrow constexpr field reads promote to int in an ICE"
     ((returned? p "g").bind (Check.iceVal Target.x86_64_linux p) == some 11),
   check "constexpr field reads have GCC's field types"
     (consts.contains (0xffffffffff, .int (.bits false 40)) && consts.contains (-2, .int .short) &&
      consts.contains (3, .int (.bits true 5)) && consts.contains (-1, .int (.bits true 33))),
   check "sizeof of a comma ending in a constexpr 16-bit field is 2"
     ((returned? p "h").bind (Check.iceVal Target.x86_64_linux p) == some 2)]

/-- An incDec node at the top of an expression statement, with its kind
and computation type replaced. -/
def retypeIncDec (k : ArithKind) (ct : QualType) : Stmt → Stmt
  | .block ls body => .block ls (body.map fun
    | .expr (.mk (.incDec pre inc l _ _ _) T c loc) => .expr (.mk (.incDec pre inc l k ct false) T c loc)
    | st => st)
  | st => st

/-- The checker requires the arithmetic of a bit-field's `++` at the
field's width when its value promotes to a type of that width, and every
integer kind in a type to be one that occurs (`IntKind.wf`). -/
def bitsCheckTests : List TestCase :=
  let (p, ds) := elabC "struct S { long y : 48; } s; void f(void) { s.y++; }"
  let retyped := { p with functions := p.functions.map fun f =>
    { f with body := f.body.map fun b => { b with body := retypeIncDec (.signed 64) (.ofType (.int .long)) b.body } } }
  let (q, ds2) := elabC "long g;"
  let withG (k : IntKind) := { q with globals := q.globals.map fun g => { g with type := .ofType (.int k) } }
  [check "a 48-bit field's ++ elaborates and checks"
     (errorIds ds == [] && (Check.checkWellTyped Target.x86_64_linux p matches .ok ())),
   check "a 48-bit field's ++ computed in long is rejected"
     (Check.checkWellTyped Target.x86_64_linux retyped matches .error _),
   check "an object of a 40-bit integer type checks"
     (errorIds ds2 == [] && (Check.checkWellTyped Target.x86_64_linux (withG (.bits false 40)) matches .ok ())),
   check "an integer type of 64 bits other than long is rejected"
     (Check.checkWellTyped Target.x86_64_linux (withG (.bits true 64)) matches .error _),
   check "an integer type of 200 bits is rejected"
     (Check.checkWellTyped Target.x86_64_linux (withG (.bits false 200)) matches .error _)]

/-- Parameter types of definitions: compatible with the prototype, and
promoted as their compatible integer type for K&R enumerations. -/
def paramTests : List TestCase :=
  [checked "a definition with a parameter compatible with the prototype's enumerated type"
     "enum E { A }; int f(enum E); int f(unsigned int x) { return x; }",
   checked "a definition with an enumerated parameter after an integer prototype"
     "enum E { A }; int f(unsigned int); int f(enum E x) { return x; }",
   checked "a K&R definition with an enumerated parameter"
     "enum E { A }; int f(x) enum E x; { return x; }",
   checked "a K&R definition with an enumerated parameter after a prototype"
     "enum E { A }; int f(unsigned int); int f(x) enum E x; { return x; }"]

/-- Rewrite the statements of every function body, through blocks. -/
partial def mapStmts (f : Stmt → Array Stmt) : Stmt → Stmt
  | .block ls body => .block ls (body.flatMap fun s => f (mapStmts f s))
  | s => s

def mapBodies (p : Program) (f : Stmt → Array Stmt) : Program :=
  { p with functions := p.functions.map fun fd =>
      { fd with body := fd.body.map fun b => { b with body := mapStmts f b.body } } }

/-- Every lifted object of variably modified type is declared by exactly
one `vmStatic` statement (`WellTyped.vmStatics`). -/
def vmStaticTests : List TestCase :=
  let (p, ds) := elabC "int f(int n, int m) { static int (*p)[n][m]; return p != 0; }"
  let ok (q : Program) : Bool := (Check.checkWellTyped Target.x86_64_linux q).isOk
  [check "a block-scope static of variably modified type elaborates" (errorIds ds).isEmpty "errors",
   check "with its vmStatic statement, the checker accepts it" (ok p) "the checker rejects it",
   check "without it, the checker rejects it (must fail)"
     (!ok (mapBodies p fun s => if s matches .vmStatic .. then #[.null] else #[s])) "the checker accepts it",
   check "with it twice, the checker rejects it (must fail)"
     (!ok (mapBodies p fun s => if s matches .vmStatic .. then #[s, s] else #[s])) "the checker accepts it"]

/-- File-scope `asm` bytes are checked as an `asm` statement's are
(`WellTyped.fileAsms`). -/
def fileAsmTests : List TestCase :=
  let (p, _) := elabC "__asm__(\"# a\"); int x;"
  let ok (q : Program) : Bool := (Check.checkWellTyped Target.x86_64_linux q).isOk
  let withBytes (t : String) (bs : Array UInt8) : Program :=
    { p with fileAsms := p.fileAsms.map ({ · with template := t, bytes := some bs }) }
  [check "a file-scope asm passes" (ok p && p.fileAsms.size == 1) "the checker rejects it",
   check "bytes that are not UTF-8 and decode to the template pass" (ok (withBytes "\uFFFD" #[0xff]))
     "the checker rejects them",
   check "bytes that are UTF-8 (must fail)" (!ok (withBytes "# a" #[0x61])) "the checker accepts them",
   check "bytes that are not the template (must fail)" (!ok (withBytes "# a" #[0xff])) "the checker accepts them"]

/-- `++`, `--`, `+=` and `-=` on pointers to variable length arrays keep
their dedicated nodes (#142; the program of
`tests/interp/progs/vla_ptr_single_eval.c`), and the checker requires a
variable length array pointee for them. -/
def vmPtrUpdateTests : List TestCase :=
  let ok (q : Program) : Bool := (Check.checkWellTyped Target.x86_64_linux q).isOk
  let (p, ds) := elabC "static int n = 4;
    static int a[4][4];
    static void put(int (**q)[4]) { *q = a + 2; }
    int main(void) {
      int (*p)[n] = a;
      int r = (p++, 0) + (put(&p), 0);
      int (*s)[n] = a;
      r += (s += 1, 0) + (put(&s), 0);
      return r;
    }"
  let ns := nodesOf p "main"
  -- `p++` on `int (*)[4]`, retyped as a `vmPtrIncDec` scaled by the
  -- constant product `4 * 4`, which `vlaSizeB` also computes for `int[4]`.
  let (f, _) := elabC "long f(int (*p)[4]) { return (long)p++; }"
  let st : QualType := .ofType (.int Target.x86_64_linux.sizeT)
  let c (k : Int) : Expr := .mk (.intConst k) st .rvalue default
  let sz : Expr := .mk (.arith .mul (.unsigned 64) (c 4) (c 4) false) st .rvalue default
  let asVM (e : Expr) : Expr := match e.node with
    | .ptrIncDec pre inc l _ => .mk (.vmPtrIncDec pre inc l sz) e.ty e.cat e.loc
    | _ => e
  [checkEq "no errors" (errorIds ds) [],
   check "the checker accepts it" (ok p),
   checkEq "p++ is one vmPtrIncDec" (count ns (·.node matches .vmPtrIncDec ..)) 1,
   checkEq "s += 1 is one vmPtrCompoundAssign" (count ns (·.node matches .vmPtrCompoundAssign ..)) 1,
   check "neither is an assignment" (count ns (·.node matches .assign ..) == 0),
   check "a fixed array pointee is rejected (must fail)"
     (ok f && !ok (mapRet asVM f) && mapRet asVM f != f) "the checker accepts it"]
where
  mapRet (g : Expr → Expr) (q : Program) : Program :=
    let atV (e : Expr) : Expr := match e with
      | .mk (.conv k x c fe _) ty cat loc => .mk (.conv k (g x) c fe []) ty cat loc
      | _ => g e
    let rec go : Stmt → Stmt
      | .block ls ss => .block ls (ss.map go)
      | .ret (some e) => .ret (some (atV e))
      | s => s
    { q with functions := q.functions.map fun f => { f with body := f.body.map fun b => { b with body := go b.body } } }

/-- The operand types of `sizeof` and `_Alignof`, VLA `sizeof`, and casts
that need no conversion (#44). -/
def typeQueryTests : List TestCase :=
  let ok (q : Program) : Bool := (Check.checkWellTyped Target.x86_64_linux q).isOk
  let rt (q : Program) : Bool := (JsonCodec.roundTrip q).toOption.isSome
  let (p, ds) := elabC "typedef struct S { int a[3]; } S; typedef int *IP;
    int f(int n, int *ip, S s) {
      S t = (S)s; IP q = (IP)ip; int *r = (int *)ip;
      int x = sizeof (int) + sizeof s + _Alignof (double) + sizeof (char[n]) + sizeof (S[2]);
      (void)t; (void)q; (void)r;
      return x;
    }"
  let ns := nodesOf p "f"
  let sizeofs := ns.filterMap fun e => match e.node with
    | .sizeofType t v _ => some (t.ty, v)
    | _ => none
  let aligns := ns.filterMap fun e => match e.node with
    | .alignofType t v _ => some (t.ty, v)
    | _ => none
  let vla := ns.filter (·.node matches .vlaSizeof ..)
  let casts := ns.filter fun e => match e.node with
    | .conv .cast x _ _ _ => e.ty.ty.same x.ty.ty
    | _ => false
  let (z, _) := elabC "int g(int *p) { return (void *)0 == (void *)(void *)0 && p != (void *)(void *)0; }"
  let (enumC, _) := elabC "enum E { A = sizeof (long), B = _Alignof (int) }; int a[sizeof (short)];"
  [checkEq "no errors" (errorIds ds) [],
   check "the checker accepts it" (ok p),
   check "the JSON round trip" (rt p),
   checkEq "constant sizeof keeps the operand type and value"
     (sizeofs.map (·.2)) #[4, 12, 24],
   check "sizeof of an expression records its type" (sizeofs.any fun (t, _) => t matches .composite _),
   checkEq "_Alignof keeps the operand type" aligns #[(.float .double, 8)],
   checkEq "a VLA sizeof is one vlaSizeof node" vla.size 1,
   check "its operand is the variable length array type"
     (vla.all fun e => match e.node with
       | .vlaSizeof t _ => (t.ty matches .array _ (.variable _))
       | _ => false),
   checkEq "identity casts are kept, typedef'd ones too" casts.size 3,
   checkEq "a cast of a null pointer constant initialises a void *" (errorIds (elabC "void *p = (void *)(void *)0;").2) [],
   check "and compares" (ok z),
   -- In C11 a function pointer compares only with a null pointer constant,
   -- not with an object pointer such as `(void *)p`; and a cast of a null
   -- pointer constant, even to its own type, is not one (6.3.2.3p3, #494).
   (let (fp, dfp) := elabC "int (*fp)(void); int g(void) { return fp == (void *)0 && (void *)0 != fp; }" "c11"
    check "a function pointer compares with a null pointer constant in C11, not with a cast of one"
      (errorIds dfp == [] && ok fp &&
        !(errorIds (elabC "int (*fp)(void); void *p; int g(void) { return fp == (void *)(void *)p; }" "c11").2).isEmpty &&
        !(errorIds (elabC "int (*fp)(void); int g(void) { return fp == (void *)(void *)0; }" "c11").2).isEmpty &&
        !(errorIds (elabC "typedef void *V; int (*fp)(void); int g(void) { return (V)(V)0 != fp; }" "c11").2).isEmpty)
      s!"{errorIds dfp}"),
   check "a constant query reading a hidden bound is rejected"
     (let (q, _) := elabC "unsigned long f(int n) { return sizeof (int (*)[n]); }"
      ok q && !ok (mapRet (fun e => match e.node with
        | .sizeofType _ v m => (.mk (.sizeofType (.ofType (.pointer (.ofType (.array (.ofType (.int .int)) (.variable "missing"))))) v m) e.ty e.cat e.loc)
        | _ => e) q)),
   check "a VLA sizeof reading a bound out of scope is rejected"
     -- The bound under the pointer is not part of the size expression, so
     -- only the scope premise sees it.
     (let (q, _) := elabC "unsigned long f(int n, int m) { return sizeof (int (*[n])[m]); }"
      let hide : QualType → QualType
        | .mk (.array (.mk (.pointer (.mk (.array el _) q2 a2)) q1 a1) n) q0 a0 =>
          .mk (.array (.mk (.pointer (.mk (.array el (.variable "missing")) q2 a2)) q1 a1) n) q0 a0
        | A => A
      ok q && !ok (mapRet (fun e => match e.node with
        | .vlaSizeof A sz => (.mk (.vlaSizeof (hide A) sz) e.ty e.cat e.loc)
        | _ => e) q) &&
        -- and the change is seen
        mapRet (fun e => match e.node with
          | .vlaSizeof A sz => (.mk (.vlaSizeof (hide A) sz) e.ty e.cat e.loc)
          | _ => e) q != q),
   check "_Alignof of an array of void is rejected"
     (let (q, _) := elabC "unsigned long f(void) { return _Alignof (char); }"
      ok q && !ok (mapRet (fun e => match e.node with
        | .alignofType _ v m => (.mk (.alignofType (.ofType (.array (.ofType .void) (.fixed 2))) v m) e.ty e.cat e.loc)
        | _ => e) q) &&
        ok (mapRet (fun e => match e.node with
        | .alignofType _ v m => (.mk (.alignofType (.ofType .void) v m) e.ty e.cat e.loc)
        | _ => e) q)),
   check "integer constant expressions still fold"
     (enumC.enums.any (·.enumerators.toList.map (·.2) == [8, 4]) && ok enumC),
   check "a wrong sizeof value is rejected" (ok w && !ok (bump w)) "accepted"]
where
  w : Program := (elabC "unsigned long w(void) { return sizeof (int); }").1
  /-- The program with its `return sizeof` values plus one. -/
  bump (q : Program) : Program := mapRet (fun e => match e.node with
    | .sizeofType t v m => (.mk (.sizeofType t (v + 1) m) e.ty e.cat e.loc)
    | _ => e) q
  /-- The program with `g` applied to the value of each `return` (and to
  the operand of a conversion there, the right operand of a comma, or the
  operand of the bounds a type name sets). -/
  mapRet (g : Expr → Expr) (q : Program) : Program :=
    let rec atV (e : Expr) : Expr := match e with
      | .mk (.conv k x c _ _) ty cat loc => .mk (.conv k (g x) c false []) ty cat loc
      | .mk (.comma x y) ty cat loc => .mk (.comma x (g y)) ty cat loc
      | .mk (.vlaBoundExpr b x r) ty cat loc => .mk (.vlaBoundExpr b x (atV r)) ty cat loc
      | _ => g e
    let rec go : Stmt → Stmt
      | .block ls ss => .block ls (ss.map go)
      | .vlaExit n s => .vlaExit n (go s)
      | .ret (some e) => .ret (some (atV e))
      | s => s
    { q with functions := q.functions.map fun f => { f with body := f.body.map fun b => { b with body := go b.body } } }

/-- Embedder builtins (`Options.builtins`) and builtin spellings (#46). -/
def builtinTests : List TestCase :=
  let ui : BuiltinType := .int .uint
  let sel : BuiltinDecl := { name := "__builtin_sel", params := #[.scalar, .common, .common], result := .common }
  let pop : BuiltinDecl := { name := "my_pop", params := #[.typed (.int .ulong)], result := .typed (.int .int) }
  let st : BuiltinDecl := { name := "my_store", params := #[.typed (.pointer ui), .typed ui], result := .typed .void }
  let bs := #[sel, pop, st]
  let elabB (src : String) : Program × Array Diagnostic :=
    let opts : Options := { builtins := bs }
    let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "t.c" src
    let (p, ds2) := Elab.elaborate opts sys tu
    (p, ds ++ ds2)
  let ok (q : Program) : Bool := (Check.checkWellTyped Target.x86_64_linux q).isOk
  let embedded (p : Program) (fn : String) : Array (String × CType × List CType) :=
    (nodesOf p fn).filterMap fun e => match e.node with
      | .builtin .embedder args n _ => some (n, e.ty.ty, args.toList.map (·.ty.ty))
      | _ => none
  let (a, da) := elabB "long f(int c, short x, long y) { return __builtin_sel(c, x, y); }
    double g(double *p, float x) { return __builtin_sel(p, x, 1); }"
  let (b, db) := elabB "const int *f(int c, int *x, const int *y) { return __builtin_sel(c, x, y); }
    int *g(int c, int *x) { return __builtin_sel(c, 0, x); }
    void *h(int c, int *x, void *y) { return __builtin_sel(c, x, y); }"
  let (c, dc) := elabB "int f(char x) { return my_pop(x); } void g(unsigned *p) { my_store(p, 3); }"
  let (n, dn) := elabC "int f(unsigned long x) { return __builtin_clzl(x) + __builtin_clzll(x) + __builtin_ctz(1u); }"
  let names := (nodesOf n "f").filterMap fun e => match e.node with
    | .builtin b _ nm _ => some (b, nm)
    | _ => none
  let cip : CType := .pointer (.mk (.int .int) { const := true } none)
  -- The program with the builtin returned (or converted there) renamed.
  let rename (nm : String) (q : Program) : Program :=
    let fix (e : Expr) : Expr := match e with
      | .mk (.conv k (.mk (.builtin bb xs _ fe) T c l) fc fa _) T' c' l' =>
        .mk (.conv k (.mk (.builtin bb xs nm fe) T c l) fc fa []) T' c' l'
      | .mk (.builtin bb xs _ fe) T c l => .mk (.builtin bb xs nm fe) T c l
      | e => e
    let rec go : Stmt → Stmt
      | .block ls ss => .block ls (ss.map go)
      | .ret (some e) => .ret (some (fix e))
      | s => s
    { q with functions := q.functions.map fun f => { f with body := f.body.map fun b => { b with body := go b.body } } }
  let (ov, _) := elabC "int f(long *r) { return __builtin_add_overflow(1, 2, r); }"
  let (tv, _) := elabC "int f(int *r) { return __builtin_sadd_overflow(1, 2, r); }"
  let packB : BuiltinDecl := { name := "__builtin_va_arg_pack", params := #[], result := .typed (.int .int) }
  let packSrc := "int g(int, ...); int f(void) { return g(1, __builtin_va_arg_pack()); }"
  let packP := (let opts : Options := { builtins := #[packB] }
    let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "t.c" packSrc
    let (p, ds2) := Elab.elaborate opts sys tu
    (p, ds ++ ds2))
  [check "a typed overflow spelling needs its fixed operand types (#121)"
     (ok ov && !ok (rename "__builtin_sadd_overflow" ov) && ok tv &&
      !ok (rename "__builtin_ssub_overflow" tv) && ok (rename "__builtin_add_overflow" tv)),
   checkEq "an embedder's __builtin_va_arg_pack is a value, also as a last argument"
     (errorIds packP.2, ok packP.1) ([], true),
   checkEq "arithmetic common arguments: no errors" (errorIds da) [],
   checkEq "the usual arithmetic conversions"
     ((embedded a "f").map (·.2.1)) #[.int .long],
   check "the common arguments are converted"
     ((embedded a "f").all (·.2.2 == [.int .int, .int .long, .int .long])),
   checkEq "with a pointer as the scalar" ((embedded a "g").map (·.2.1)) #[.float .float],
   check "the checker accepts them" (ok a),
   check "the program records the builtins" (a.builtins == bs),
   check "the JSON round trip" ((JsonCodec.roundTrip a).toOption.isSome),
   checkEq "pointer common arguments: no errors" (errorIds db) [],
   checkEq "the composite pointer type"
     (((embedded b "f").map (·.2.1)) ++ (embedded b "g").map (·.2.1) ++ (embedded b "h").map (·.2.1))
     #[cip, .pointer (.ofType (.int .int)), .pointer (.ofType .void)],
   check "the checker accepts those" (ok b),
   checkEq "typed parameters: no errors" (errorIds dc) [],
   checkEq "typed arguments are converted" ((embedded c "f").map (·.2.2)) #[[.int .ulong]],
   check "the checker accepts typed ones" (ok c),
   check "a wrong result type is rejected"
     (!ok { a with builtins := #[{ sel with result := .typed (.int .int) }] }),
   check "an undeclared embedder builtin is rejected" (!ok { a with builtins := #[] }),
   checkEq "too few arguments" (errorIds (elabB "int f(int c) { return __builtin_sel(c, 1); }").2)
     ["expr.builtin-args"],
   checkEq "no common type" (errorIds (elabB "int f(int c, int *p) { return __builtin_sel(c, p, 1.0); }").2)
     ["expr.builtin-args"],
   checkEq "no composite pointer type"
     (errorIds (elabB "int f(int c, int *p, long *q) { return *__builtin_sel(c, p, q); }").2)
     ["expr.builtin-args"],
   checkEq "a scalar argument that is not" (errorIds (elabB "struct S { int a; } s; int f(void) { return __builtin_sel(s, 1, 2); }").2)
     ["expr.type"],
   checkEq "a null pointer constant (void *)0 takes the other pointer's type"
     (let (q, ds) := elabB "int *f(int c, int *p) { return __builtin_sel(c, p, (void *)0); }
        int (*g(int c, int (*fp)(void)))(void) { return __builtin_sel(c, (void *)0, fp); }"
      (errorIds ds, ok q, ((embedded q "f").map (·.2.1)) ++ (embedded q "g").map (·.2.1)))
     ([], true, #[.pointer (.ofType (.int .int)),
       .pointer (.ofType (.function (.mk (.ofType (.int .int)) [] false true)))]),
   checkEq "a long double result is accepted (x87 extended), a long double _Complex one is unsupported"
     (let ld : BuiltinDecl := { name := "ld", params := #[], result := .typed (.float .longDouble) }
      let ldc : BuiltinDecl := { name := "ldc", params := #[], result := .typed (.complex .longDouble) }
      let opts : Options := { builtins := #[ld, ldc] }
      let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "t.c" "void f(void) { ld(); } void g(void) { ldc(); }"
      errorIds (ds ++ (Elab.elaborate opts sys tu).2))
     ["unsupported.long-double"],
   checkEq "on the 64-bit long double target a long double result and argument are accepted"
     (let ld : BuiltinDecl := { name := "ld", params := #[.typed (.float .longDouble)], result := .typed (.float .longDouble) }
      let ldc : BuiltinDecl := { name := "ldc", params := #[], result := .typed (.complex .longDouble) }
      let opts : Options := { builtins := #[ld, ldc], target := Target.x86_64_linux_ldbl64 }
      let src := "long double f(double x) { return ld(x); } void g(void) { ldc(); }"
      let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "t.c" src
      let (q, ds2) := Elab.elaborate opts sys tu
      let (tu', _, sys') := Syntax.parseTextFull opts.dialect "t.c" "long double f(double x) { return ld(x); }"
      let (q', _) := Elab.elaborate opts sys' tu'
      (errorIds (ds ++ ds2), (Check.checkWellTyped Target.x86_64_linux_ldbl64 q').isOk,
        (embedded q "f").map (·.2)))
     (["unsupported.long-double"], true, #[(.float .longDouble, [.float .longDouble])]),
   check "every builtin type's C spelling reads back as it"
     (let bases : List BuiltinType := BuiltinType.baseNames.map (·.2)
      let qs : List BuiltinQuals := [{}, { const := true }, { volatile := true, restrict := true },
        { const := true, volatile := true, restrict := true }]
      let ts := bases ++ (bases.flatMap fun b => qs.map (.pointer b ·)) ++
        (qs.flatMap fun q => qs.map fun q' => .pointer (.pointer (.int .char) q) q')
      ts.all fun t => BuiltinType.parse? t.spelling == some t),
   checkEq "builtin spellings: no errors" (errorIds dn) [],
   checkEq "the spellings are kept"
     names #[(.clz 64, "__builtin_clzl"), (.clz 64, "__builtin_clzll"), (.ctz 32, "__builtin_ctz")],
   check "and round-trip" ((JsonCodec.roundTrip n).toOption.isSome),
   check "--emit=c prints the spellings and the embedder's calls"
     (let out (q : Program) := Emit.emitC Target.x86_64_linux Dialect.default q
      let has (q : Program) (t : String) := ((out q).splitOn t).length > 1
      has n "__builtin_clzl(" && has n "__builtin_clzll(" && has a "__builtin_sel(" && has c "my_store(")]

/-- The conversion of each assignment statement's right operand, rewritten
by `g` (for the checker's must-fail tests). -/
def mapAssignConv (g : ConvKind → Bool → Option Bool) (q : Program) : Program :=
  mapBodies q fun
    | .expr (.mk (.assign l (.mk (.conv k x c _ _) rt rc rl)) t cat loc) =>
      #[.expr (.mk (.assign l (.mk (.conv k x ((g k c).getD c) false []) rt rc rl)) t cat loc)]
    | s => #[s]

/-- Variadic embedder builtins (`BuiltinDecl.variadic`, #77). -/
def variadicBuiltinTests : List TestCase :=
  let note : BuiltinDecl :=
    { name := "__builtin_note", params := #[.typed (.pointer (.int .char) { const := true })],
      result := .typed .void, variadic := true }
  let elabB (src : String) : Program × Array Diagnostic :=
    let opts : Options := { builtins := #[note] }
    let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "t.c" src
    let (p, ds2) := Elab.elaborate opts sys tu
    (p, ds ++ ds2)
  let ok (q : Program) : Bool := (Check.checkWellTyped Target.x86_64_linux q).isOk
  let (p, ds) := elabB "struct S { int a; } s; void f(char c, float x, long l, int *q) {
      __builtin_note(\"a\"); __builtin_note(\"%d %f %ld %p\", c, x, l, q); __builtin_note(\"%d\", s); }"
  let argTys := (nodesOf p "f").filterMap fun e => match e.node with
    | .builtin .embedder args _ _ => some (args.toList.drop 1 |>.map (·.ty.ty))
    | _ => none
  -- The builtin with its extra arguments unpromoted (a `char` and a `float`).
  let unpromote (q : Program) : Program := mapBodies q fun
    | .expr (.mk (.builtin .embedder args n _) t c l) =>
      #[.expr (.mk (.builtin .embedder (args.map fun a => match a.node with
        | .conv .defaultArgPromotion x _ _ _ => x
        | _ => a) n false) t c l)]
    | s => #[s]
  let rt (q : Program) : Bool := (JsonCodec.roundTrip q).toOption.isSome
  [checkEq "no errors" (errorIds ds) [],
   check "the checker accepts it" (ok p),
   checkEq "the further arguments get the default argument promotions" argTys
     (#[[], [.int .int, .float .double, .int .long, .pointer (.ofType (.int .int))],
      [.composite 1]] : Array (List CType)),
   check "unpromoted further arguments are rejected (must fail)" (!ok (unpromote p)),
   check "the program's declaration round-trips with variadic"
     (rt p && p.builtins == #[note] &&
      ((JsonCodec.encodeString p).splitOn "\"variadic\":true").length == 2),
   check "a non-variadic declaration is written without it"
     (((Json.render (JsonCodec.builtinToJson { note with variadic := false })).splitOn "variadic").length == 1),
   check "and reads back"
     ((JsonCodec.builtinOfJson (JsonCodec.builtinToJson note)).toOption == some note),
   checkEq "too few arguments" (errorIds (elabB "void f(void) { __builtin_note(); }").2) ["expr.builtin-args"],
   checkEq "a void further argument" (errorIds (elabB "void g(void); void f(void) { __builtin_note(\"\", g()); }").2)
     ["expr.void-argument"],
   checkEq "the fixed arguments are still converted"
     (errorIds (elabB "void f(int *p) { __builtin_note(p, 1); }").2) ["conv.incompatible-pointer"],
   check "--emit=c keeps every argument, with its promoted type (review of #86)"
     (let (p2, ds2) := elabB (Emit.emitC Target.x86_64_linux Dialect.default p)
      let argTys2 := (nodesOf p2 "f").filterMap fun e => match e.node with
        | .builtin .embedder args _ _ => some (args.toList.drop 1 |>.map (·.ty.ty))
        | _ => none
      errorIds ds2 == [] && argTys2 == argTys && ok p2)]

/-- `typeof` operands among the parameters that `--emit=c` leaves in the
body (as before #207), where printing them in a declarator would lose
the order of the entry's evaluations or a bound the body needs (review of
#207 and #227). The output is then the one GCC rejects, as before: these
check that the operand is not moved. -/
def typeofFallbackTests : List TestCase :=
  let out (src : String) : String := Emit.emitC Target.x86_64_linux Dialect.default (elabC src).1
  let has (t s : String) : Bool := (t.splitOn s).length > 1
  -- An outermost bound after the operand: both in the declarator, the
  -- operand first (#207; it fell back to the body, which GCC rejected,
  -- `int (*a_in)[__vla_bound_0]`).
  let o1 := out "int m(int);
    int g(void *p, __typeof__(*(int (*)[m(1)])p) a[1 + m(2)], int (*r)[m(3)]) { return a != 0; }"
  -- A bound with elements of size 0, which a split parameter's body
  -- could not recompute: the parameter is not split, and the body refers
  -- to the bound through its type (#207 and its Codex review; it fell
  -- back to the body, which GCC rejected, `struct E (*q_in)[__vla_bound_0]`,
  -- and then stored it to a thread-local object, which a recursive call
  -- overwrote).
  let src2 := "struct E {}; int m(int);
    int f(int n, void *p, __typeof__(*(struct E (*)[m(n)])p) *q, int (*r)[m(n)]) {
      struct E (*z)[sizeof *q + 1] = 0; __typeof__ (*q) *w = q; return (int)sizeof *q + (z != 0) + (w != 0); }"
  let p2 := (elabC src2).1
  let o2 := out src2
  let (p2b, ds2b) := elabC o2
  -- Two such bounds.
  let src4 := "struct E {}; int m(int);
    int f(int n, void *p, __typeof__(*(struct E (*)[m(n)][m(n + 1)])p) *q, int (*r)[m(n)]) { return (int)sizeof *q; }"
  let p4 := (elabC src4).1
  let o4 := out src4
  -- (A program's own object `__asm__`-labelled as a declarator sink is
  -- not one: `--emit=decls` keeps the assignment to it.)
  let d3 (bound : String) := Emit.Normal.decls Target.x86_64_linux (elabC ("static _Thread_local volatile int saved __asm__(\"__lcf_fenv_s\");
    int f(int n, int (*r)[" ++ bound ++ "]) { return r != 0; }")).1
  let src5 := "static int o; static int m(int d, int v) { o = o * 10 + d; return v; }
    int g(void *p, __typeof__(*(int (*)[m(1, 1)])p) a[1 + m(2, 2)], int (*r)[m(3, 3)]) { return a != 0; }
    int main(void) { int x[8]; g(x, (void *)x, 0); return o; }"
  let runs (q : Program) : List String :=
    (Interp.run q Target.x86_64_linux {}).observations.toList.map (·.outcome.render)
  [check "an operand before an outermost bound is printed in the declarator with it"
     (has o1 "__typeof__ (*((int (*)[(m(1))])p)) a_in[(1 + (m(2)))], int (*r)[(m(3))]" &&
      !has o1 "(void)(*((__vla_bound_0 = (m(1)))") o1,
   check "a parameter with a bound of elements of size 0 is not split; the body uses its type"
     (has o2 "__typeof__ (*((struct E (*)[(m(n))])p)) *q, int (*r)[(m(n))]" && !has o2 "q_in" &&
      has o2 "sizeof (*(0 ? q : 0))" && has o2 "__typeof__ ((*(0 ? q : 0))) *w" && !has o2 "__lcf_bound") o2,
   checkEq "and the output elaborates without errors" (errorIds ds2b) [],
   checkEq "to the same declarations and bodies" (Emit.Normal.decls Target.x86_64_linux p2b)
     (Emit.Normal.decls Target.x86_64_linux p2),
   checkEq "and is a fixed point" (Emit.emitC Target.x86_64_linux Dialect.default p2b) o2,
   check "two bounds of elements of size 0: not split either" (!has o4 "q_in" && has o4 "sizeof (*(0 ? q : 0))") o4,
   checkEq "and the output has the original's declarations and bodies"
     (Emit.Normal.decls Target.x86_64_linux (elabC o4).1) (Emit.Normal.decls Target.x86_64_linux p4),
   check "an object labelled as a declarator sink is the program's own" (d3 "saved = n" != d3 "n") (d3 "saved = n"),
   -- The order of the evaluations: the operand, the outermost bound,
   -- then the later parameter's bound, in the original and in the output,
   -- as the interpreter runs them (Codex review of #207).
   checkEq "the operand, the outer bound and the later bound run in order" (runs (elabC src5).1) ["exit 123"],
   checkEq "and so in the output" (runs (elabC (out src5)).1) ["exit 123"]]

/-- Outermost parameter bounds with floating-point operations in the scope
of `#pragma STDC FENV_ACCESS ON`, printed in their declarators, before the
bounds of later variably modified parameters (#227); a discarded
operation is stored to a file-scope `volatile` object there
(`Emit.fenvDeclSink`), which `--emit=decls` lists as the operation. -/
def fenvDeclaratorTests : List TestCase :=
  let src := "int m(int, int);\n#pragma STDC FENV_ACCESS ON\n" ++
    "int k1(double d, int a[m(1, (int)(d * 2.0))], int (*r)[m(2, 1)]) { return a != 0; }\n" ++
    "int k2(double d, int a[((void)(1.0 / d), m(1, 2))], int (*r)[m(2, 1)]) { return a != 0; }\n" ++
    "int t1(double d, int n, int (*p)[m(1, n)], __typeof__(p[m(2, (int)(d * 0.5))]) *q, int (*r)[m(3, n)]) " ++
    "{ return (int)sizeof *q; }\n"
  let (p, ds) := elabC src
  let out := Emit.emitC Target.x86_64_linux Dialect.default p
  let (p2, ds2) := elabC out
  let has (t s : String) : Bool := (t.splitOn s).length > 1
  let p4 := (elabC ("#pragma STDC FENV_ACCESS ON\nstatic int two(int a, int b) { return a + b; }\n" ++
    "int k(double d, int a[two(((void)(1.0 / d), 1), ((void)(2.0 / d), 2))], int (*r)[two(1, 1)]) " ++
    "{ return a != 0; }\nint main(void) { int x[4]; return k(2.0, x, 0) + 4; }\n")).1
  let out4 := Emit.emitC Target.x86_64_linux Dialect.default p4
  let runs (q : Program) : List String :=
    (Interp.run q Target.x86_64_linux {}).observations.toList.map (·.outcome.render)
  [checkEq "no errors" (errorIds ds) [],
   check "the outer bound with a floating-point operation is the declarator's"
     (has out "int a[(m(1, ((int)(d * __lcf_fenv))))]" && !has out "__vla_bound_param1 =") out,
   check "a discarded operation is stored to a volatile object in the declarator"
     (has out "_Thread_local volatile double __lcf_fenv_s;" &&
      has out "int a[(((void)(__lcf_fenv_s = (__lcf_fenv_1 / d))), (m(1, 2)))]") out,
   check "a typeof operand with one is the declarator's too (#207)"
     (has out "__typeof__ (p_in[(m(2, ((int)(d * __lcf_fenv_2))))]) *q_in") out,
   checkEq "the output elaborates without errors" (errorIds ds2) [],
   checkEq "to the same declarations and bodies" (Emit.Normal.decls Target.x86_64_linux p2)
     (Emit.Normal.decls Target.x86_64_linux p),
   checkEq "and is a fixed point" (Emit.emitC Target.x86_64_linux Dialect.default p2) out,
   -- Two discarded operations in unsequenced arguments: each has its own
   -- object, so the output does not write one object unsequenced (Codex
   -- review of #227: it did, `ub unsequenced`, with one object per type).
   check "two discarded operations in unsequenced operands have objects of their own"
     (has out4 "__lcf_fenv_s = " && has out4 "__lcf_fenv_s_1 = ") out4,
   checkEq "and the output runs as the original does" (runs (elabC out4).1) (runs p4)]

/-- The conversions of cast expressions (`fromCast`, #77). -/
def castFlagTests : List TestCase :=
  let ok (q : Program) : Bool := (Check.checkWellTyped Target.x86_64_linux q).isOk
  let src := "typedef struct S { int a; } S;
    void *vp; char *q, *r; int i, j, *ip, *z; long l, m, pl; double d; _Bool b; S s, t;
    void f(void) {
      q = vp; r = (char *)vp; l = i; m = (long)i; t = (S)s; z = (int *)0;
      b = (_Bool)d; pl = (long)r; ip = (int *)16; (void)q; m = (long)(char)(short)i;
      int k = (int)d; j = i;
    }"
  let (p, ds) := elabC src
  let ns := nodesOf p "f"
  let flagged := ns.filterMap fun e => match e.node with
    | .conv k _ true _ _ => some k
    | _ => none
  let unflaggedPtr := count ns fun e => e.node matches .conv .pointerToPointer _ false _ _
  let castKinds (q : Program) : Array ConvKind := (nodesOf q "f").filterMap fun e => match e.node with
    | .conv k _ true _ _ => some k
    | _ => none
  let out := Emit.emitC Target.x86_64_linux Dialect.default p
  let (p2, ds2) := elabC out
  let json := JsonCodec.encodeString p
  let (at1, _) := elabC "_Atomic(int *) a; int *p; void f(void) { __atomic_store_n(&a, (int *)p, 0); }"
  -- (The test elaborates without the predefined macros.)
  let (at2, _) := elabC ((Emit.emitC Target.x86_64_linux Dialect.default at1).replace "__ATOMIC_RELAXED" "0")
  -- (`exprNodes` does not reach atomic operations; the encoding does.)
  let nflag (q : Program) := ((JsonCodec.encodeString q).splitOn "\"fromCast\":true").length - 1
  [checkEq "no errors" (errorIds ds) [],
   check "the checker accepts it" (ok p),
   checkEq "each cast expression is one flagged conversion, of its kind" flagged
     #[.pointerToPointer, .cast, .cast, .nullToPointer, .toBool, .pointerToInt, .intToPointer,
       .toVoid, .cast, .cast, .cast, .cast],
   checkEq "the implicit conversion of q = vp is not flagged" unflaggedPtr 1,
   check "no implicit conversion is flagged"
     (ns.all fun e => match e.node with
       | .conv .lvalue _ c _ _ | .conv .arrayDecay _ c _ _ | .conv .functionDecay _ c _ _ | .conv .assign _ c _ _ => !c
       | _ => true),
   check "the JSON round trip keeps the flags" ((JsonCodec.roundTrip p).toOption.isSome),
   check "fromCast is written only when true"
     ((json.splitOn "\"fromCast\":true").length == flagged.size + 1 &&
      (json.splitOn "\"fromCast\":false").length == 1) s!"{(json.splitOn "\"fromCast\"").length - 1}",
   check "a conversion without fromCast reads as not flagged"
     (match JsonCodec.decodeString (json.replace ",\"fromCast\":true" "") with
      | .ok q => castKinds q == #[] && ok q == false
      | .error _ => false),
   check "--emit=c keeps every cast (it may add more)"
     (errorIds ds2 == [] && flagged.all fun k => (castKinds p2).contains k) s!"{out}",
   check "a flagged lvalue conversion is rejected (must fail)"
     (!ok (mapBodies p fun
        | .expr (.mk (.assign l (.mk (.conv .lvalue x _ _ _) rt rc rl)) t cat loc) =>
          #[.expr (.mk (.assign l (.mk (.conv .lvalue x true false []) rt rc rl)) t cat loc)]
        | s => #[s])),
   check "a flagged assign conversion is rejected (must fail)"
     (!ok (mapAssignConv (fun k _ => if k == .assign then some true else none) p)),
   check "an unflagged identity cast is rejected (must fail)"
     (!ok (mapAssignConv (fun k _ => if k == .cast then some false else none) p)),
   check "an atomic builtin's cast operand stays a cast in --emit=c (review of #86)"
     (nflag at1 == 1 && nflag at2 == 1) s!"{nflag at1} {nflag at2}",
   check "a floating operand of an integer constant needs a cast (review of #86)"
     (let (z, dz) := elabC "int *f(void) { return (int)0.5; }"
      let unflag (q : Program) : Program := mapBodies q fun
        | .ret (some (.mk (.conv k (.mk (.conv k' x _ _ _) t' c' l') c0 _ _) t c l)) =>
          #[.ret (some (.mk (.conv k (.mk (.conv k' x false false []) t' c' l') c0 false []) t c l))]
        | s => #[s]
      errorIds dz == [] && ok z && !ok (unflag z) &&
        errorIds (elabC "int a[(int)1.5]; _Static_assert((_Bool)0.5, \"\");").2 == []),
   check "an unflagged pointer conversion is accepted"
     (ok (mapAssignConv (fun k _ => if k == .pointerToPointer then some false else none) p))]

/-- The `for` statements of a body, with their first clauses. -/
def forInits (p : Program) (fn : String) : Array ForInit :=
  ((body? p fn).map stmts).getD #[] |>.filterMap fun
    | .for _ _ _ i => some i
    | _ => none

/-- The subscript flags of the `deref` nodes of a body, in order. -/
def subscriptFlags (p : Program) (fn : String) : Array Bool :=
  (nodesOf p fn).filterMap fun e => match e.node with
    | .deref _ sb => some sb
    | _ => none

/-- The texts of the `pragma` statements of a body, in order. -/
def pragmaStmts (p : Program) (fn : String) : Array String :=
  ((body? p fn).map stmts).getD #[] |>.filterMap fun
    | .pragma d => some d.text
    | _ => none

/-- The `asm` statements' infos of a body. -/
def asmInfos (p : Program) (fn : String) : Array AsmInfo :=
  ((body? p fn).map stmts).getD #[] |>.filterMap fun
    | .asm a _ _ => some a
    | _ => none

/-- Source facts (#70, #101): subscripts, clobbers written with `%`, the
first clauses of `for` statements, `__func__`, and pragmas. Each through
the elaborator, the JSON round trip, `--emit=c` and its elaboration, and
the checker. -/
def sourceFactTests : List TestCase :=
  let ok (q : Program) : Bool := (Check.checkWellTyped Target.x86_64_linux q).isOk
  let rt (q : Program) : Bool := (JsonCodec.roundTrip q).toOption.isSome
  let emit (q : Program) : String := Emit.emitC Target.x86_64_linux Dialect.default q
  let occurrences (hay needle : String) : Nat := (hay.splitOn needle).length - 1
  -- Subscripts.
  let (ps, dss) := elabC "struct S { int a[2]; }; int f(int *p, int i, int a[3], struct S *s) {
      return p[i] + *p + i[p] + a[1] + s->a[0] + (*s).a[1]; }"
  let ps2 := (elabC (emit ps)).1
  let unflagDerefs (q : Program) (flag : Bool) : Program := mapBodies q fun
    | .ret (some e) =>
      let rec go (e : Expr) : Expr := match e with
        | .mk (.deref x _) t c l => .mk (.deref (go x) flag) t c l
        | .mk (.arith op k a b fe) t c l => .mk (.arith op k (go a) (go b) fe) t c l
        | .mk (.conv k x f fe _) t c l => .mk (.conv k (go x) f fe []) t c l
        | .mk (.member x i j) t c l => .mk (.member (go x) i j) t c l
        | e => e
      #[.ret (some (go e))]
    | s => #[s]
  -- Clobbers.
  let (pa, dsa) := elabC "void f(void) { __asm__ volatile (\"\" ::: \"%rax\", \"memory\", \"rbx\", \"%rcx\"); }"
  let withPercent (q : Program) (ix : Array Nat) : Program := mapBodies q fun
    | .asm a o i => #[.asm { a with percentClobbers := ix } o i]
    | s => #[s]
  -- First clauses of `for` statements.
  let forSrc := "int g(int);
    int f(int n) {
      int s = 0, k;
      for (int i = 0; i < n; i++) s += i;
      for (k = 0; k < n; k++) s += k;
      for (int a = 1, b = 2; a < b; a++) s += a;
      for (;;) break;
      for (; s < (int){ 3 };) s++;
      for (int m; ; ) { m = 1; s += m; break; }
      for (int v[n]; s < 9; s++) v[0] = s;
      for ((void)g(1); k > 0; k--) s += ({ for (int z = 0; z < 1; z++) s++; 1; });
      return s; }"
  let (pf, dsf) := elabC forSrc
  let pf2 := (elabC (emit pf)).1
  -- `__func__`.
  let (pn, dsn) := elabC "const char *f(void) { return __func__; } const char *g(void) { return __FUNCTION__ == __func__ ? \"g\" : 0; }"
  -- Pragmas: each with its own text.
  let pragmaSrc := "#pragma GCC diagnostic push
struct S {
#pragma GCC diagnostic ignored \"-Wpadded\"
  int a; };
int f(void) {
#pragma STDC FP_CONTRACT OFF
  struct T {
#pragma GCC diagnostic warning \"-Wpadded\"
    int b; } t = { 1 };
  if (t.b)
#pragma GCC diagnostic push
    return ({ int u = 1;
#pragma message \"tab	here\"
      u; }) + (int)sizeof(struct U {
#pragma GCC diagnostic ignored \"-Wformat\"
        int c; });
#pragma GCC unroll 4
  for (int i = 0, j = 1; i < j; i++)
    ;
  return 0;
}
#pragma frobnicate here
int x;
"
  let (pp, dsp) := elabC pragmaSrc
  -- `_Pragma` needs the preprocessor; `pp0` has no pragmas.
  let pp0 := (elabC "int x;").1
  let pp2 := ((LeanCFrontend.elaborateOpts {} (emit pp)).toOption).getD pp0
  let inert (t : String) : String := Pragma.inertPrefix ++ t
  let bodyPragmas := #["STDC FP_CONTRACT OFF", "GCC diagnostic warning \"-Wpadded\"",
    "GCC diagnostic ignored \"-Wformat\"", "GCC diagnostic push", "GCC unroll 4"]
  let filePragmas := #["GCC diagnostic push", "GCC diagnostic ignored \"-Wpadded\"", "frobnicate here"]
  -- The pragmas of the bodies of the statement expressions of `f`.
  let stmtExprPragmas (q : Program) : Array String := (nodesOf q "f").flatMap fun e => match e.node with
    | .stmtExpr _ body _ => body.filterMap fun | .pragma d => some d.text | _ => none
    | _ => #[]
  [checkEq "subscripts: no errors" (errorIds dss) [],
   checkEq "subscripts: p[i], *p, i[p], a[1], s->a[0] and (*s).a[1]" (subscriptFlags ps "f")
     #[true, false, true, true, true, false, true, false],
   check "subscripts: the checker accepts them" (ok ps),
   check "subscripts: the JSON round trip keeps them" (rt ps),
   checkEq "subscripts: written only when true" (occurrences (JsonCodec.encodeString ps) "\"subscript\":true",
     occurrences (JsonCodec.encodeString ps) "\"subscript\":false") (5, 0),
   check "subscripts: --emit=c prints them as written, and they elaborate back"
     (subscriptFlags ps2 "f" == subscriptFlags ps "f" && (emit ps).contains "(p[i])") (emit ps),
   check "subscripts: a subscript of a pointer that is not a sum is rejected (must fail)"
     (!ok (unflagDerefs ps true)),
   check "subscripts: no subscript flag is accepted" (ok (unflagDerefs ps false)),
   checkEq "subscripts: of a pointer to function, which GCC rejects, are rejected"
     (errorIds (elabC "void g(void); void (*f(void (*p)(void)))(void) { return &p[1]; }").2) ["expr.subscript"],
   check "subscripts: the checker rejects one of a pointer to function (must fail)"
     (let q := (elabC "void g(void); void (*f(void (*p)(void)))(void) { return &*(p + 1); }").1
      ok q && !ok (mapBodies q fun
        | .ret (some (.mk (.addrOf (.mk (.deref x _) t c l)) t' c' l')) =>
          #[.ret (some (.mk (.addrOf (.mk (.deref x true) t c l)) t' c' l'))]
        | s => #[s])),
   checkEq "clobbers: no errors" (errorIds dsa) [],
   checkEq "clobbers: without '%', with the indices of those written with it"
     ((asmInfos pa "f").map fun a => (a.clobbers, a.percentClobbers))
     #[(#["rax", "memory", "rbx", "rcx"], #[0, 3])],
   check "clobbers: the checker accepts them, and the JSON round trip keeps them" (ok pa && rt pa),
   check "clobbers: --emit=c prints them as written"
     ((emit pa).contains "\"%rax\", \"memory\", \"rbx\", \"%rcx\"" &&
       (asmInfos (elabC (emit pa)).1 "f").map (·.percentClobbers) == #[#[0, 3]]) (emit pa),
   check "clobbers: indices out of order or out of range are rejected (must fail)"
     (!ok (withPercent pa #[3, 0]) && !ok (withPercent pa #[4]) && !ok (withPercent pa #[1, 1])),
   check "clobbers: the decoder rejects indices out of range (must fail)"
     ((JsonCodec.decodeString ((JsonCodec.encodeString pa).replace "\"percentClobbers\":[0,3]"
       "\"percentClobbers\":[0,7]")).toOption.isNone),
   checkEq "for: no errors" (errorIds dsf) [],
   checkEq "for: the first clauses"
     (forInits pf "f").toList
     [.decl #["i"], .expr, .decl #["a", "b"], .none, .none, .decl #["m"], .decl #["v"], .expr],
   check "for: the clause and the loop are a block"
     (((body? pf "f").map stmts).getD #[] |>.any fun
       | .block #["i"] #[.init "i" _, .for _ _ _ (.decl #["i"])] => true
       | _ => false),
   check "for: the checker accepts them" (ok pf),
   check "for: the JSON round trip keeps them" (rt pf &&
     occurrences (JsonCodec.encodeString pf) "\"init\":{\"kind\":\"decl\",\"objects\":[\"a\",\"b\"]}" == 1 &&
     occurrences (JsonCodec.encodeString pf) "\"init\":{\"kind\":\"expr\"}" == 2),
   check "for: --emit=c prints a clause the header can hold, which elaborates back"
     ((emit pf).contains "for (int i = 0; i < n; i++)" && (emit pf).contains "for (k = 0; k < n; k++)" &&
       (emit pf).contains "for (int m;;)" &&
       ((forInits pf2 "f").filter (· != .none)).size == 4) s!"{emit pf}\n{repr (forInits pf2 "f")}",
   check "for: a first clause in a loop that does not end its block is rejected (must fail)"
     (!ok (mapBodies pf fun
       | .block ls #[st, .for c s b i] => #[.block ls #[st, .for c s b i, .null]]
       | s => #[s])),
   check "for: a first clause of a loop outside its block is rejected (must fail)"
     (!ok (mapBodies pf fun
       | .block _ #[.expr e, .for c s b i] => #[.expr e, .for c s b i]
       | s => #[s])),
   check "for: an expression clause without its statement is rejected (must fail)"
     (!ok (mapBodies pf fun
       | .block ls #[.expr _, .for c s b .expr] => #[.block ls #[.null, .for c s b .expr]]
       | s => #[s])),
   check "for: a declaration of an object of another block is rejected (must fail)"
     (!ok (mapBodies pf fun
       | .block ls #[st, .for c s b (.decl _)] => #[.block ls #[st, .for c s b (.decl #["s"])]]
       | s => #[s])),
   check "for: a declaration of an object twice is rejected (must fail)"
     (!ok (mapBodies pf fun
       | .block ls #[st, .for c s b (.decl #["i"])] => #[.block ls #[st, .for c s b (.decl #["i", "i"])]]
       | s => #[s])),
   check "for: a declaration of no object is rejected (must fail)"
     (!ok (mapBodies pf fun
       | .block ls #[st, .for c s b (.decl _)] => #[.block ls #[st, .for c s b (.decl #[])]]
       | s => #[s])),
   check "for: a declaration whose statements are not its own is rejected (must fail)"
     (!ok (mapBodies pf fun
       | .block ls #[.init "i" st, .for c s b (.decl #["i"])] => #[.block ls #[.init "s" st, .for c s b (.decl #["i"])]]
       | s => #[s]) &&
      !ok (mapBodies pf fun
       | .block ls #[.init "i" _, .for c s b (.decl #["i"])] => #[.block ls #[.null, .for c s b (.decl #["i"])]]
       | s => #[s])),
   checkEq "for: a declaration of only a tag is rejected"
     (errorIds (elabC "int f(void) { for (struct S { int a; };;) break; return 0; }").2) ["stmt.for-decl"],
   check "for: without first clauses, the checker accepts it"
     (ok (mapBodies pf fun
       | .block ls body => #[.block ls (body.map fun | .for c s b _ => .for c s b .none | x => x)]
       | s => #[s])),
   checkEq "__func__: no errors" (errorIds dsn) [],
   checkEq "__func__: one array per function, marked" (pn.strings.map fun sd => (sd.units.size, sd.func))
     #[(2, true), (2, true), (2, false)],
   check "__func__: the JSON round trip keeps the mark, written only when true"
     (rt pn && occurrences (JsonCodec.encodeString pn) "\"func\":true" == 2 &&
       occurrences (JsonCodec.encodeString pn) "\"func\":false" == 0),
   checkEq "pragmas: only the unknown ones are warned about" (warningIds dsp) ["pragma.ignored", "pragma.ignored"],
   checkEq "pragmas: no errors" (errorIds dsp) [],
   checkEq "pragmas: outside function bodies, in order" (pp.pragmas.map (·.text)) filePragmas,
   checkEq "pragmas: in the body, in order, those of a type name before its statement"
     (pragmaStmts pp "f") bodyPragmas,
   checkEq "pragmas: in a statement expression, as its statement" (stmtExprPragmas pp)
     #["message \"tab\there\""],
   check "pragmas: positions" ((pp.pragmas.map (·.loc.line)) == #[1, 3, 22]),
   check "pragmas: the checker accepts them, and the JSON round trip keeps them" (ok pp && rt pp),
   check "pragmas: --emit=c prints as written only those it can, the others inert"
     (let out := emit pp
      out.contains "#pragma lean_cfront inert GCC diagnostic ignored \"-Wpadded\"" &&
      out.contains "#pragma lean_cfront inert frobnicate here" &&
      out.contains "  #pragma STDC FP_CONTRACT OFF" &&
      out.contains "_Pragma(\"lean_cfront inert message \\\"tab\there\\\"\")" &&
      !out.contains "#pragma GCC diagnostic")
     (emit pp),
   check "pragmas: --emit=c prints a loop pragma directly before its loop, in the clause's block"
     ((emit pp).contains "    #pragma GCC unroll 4\n    for (; i < j; i++)") (emit pp),
   check "pragmas: they elaborate back, as printed, and --emit=c is a fixed point"
     (pp2.pragmas.map (·.text) == filePragmas.map inert &&
      pragmaStmts pp2 "f" == #["STDC FP_CONTRACT OFF", inert "GCC diagnostic warning \"-Wpadded\"",
        inert "GCC diagnostic ignored \"-Wformat\"", inert "GCC diagnostic push", "GCC unroll 4"] &&
      stmtExprPragmas pp2 == #[inert "message \"tab\there\""] &&
      emit pp2 == emit pp)
     s!"{emit pp2}\n{repr (pp2.pragmas.map (·.text))}\n{repr (pragmaStmts pp2 "f")}\n{repr (stmtExprPragmas pp2)}",
   check "pragmas: a loop pragma no loop follows is printed inert"
     ((emit (mapBodies pp fun
       | .ret e => #[.pragma { text := "GCC unroll 8", loc := default }, .ret e]
       | s => #[s])).contains "#pragma lean_cfront inert GCC unroll 8"),
   check "pragmas: a labelled pragma is printed after a null statement"
     ((emit (mapBodies pp fun
       | .pragma d => #[.label "L" (.pragma d)]
       | s => #[s])).contains "L: ;\n  #pragma STDC FP_CONTRACT OFF"),
   check "pragmas: a program's diagnostic pragmas do not apply to the output, whose order differs"
     (let q := (elabC "#pragma GCC diagnostic push\n#pragma GCC diagnostic error \"-Wpadded\"\nint k(void) { return 0; }\n#pragma GCC diagnostic pop\nstruct Q { char c; int x; } q;").1
      !(emit q).contains "#pragma GCC diagnostic" &&
      (emit q).contains "#pragma lean_cfront inert GCC diagnostic error \"-Wpadded\"") ,
   checkEq "pragmas: scalar_storage_order, which the frontend does not model, is rejected"
     (errorIds (elabC "#pragma scalar_storage_order big-endian\nstruct S { unsigned a; } s = { 1 };").2)
     ["unsupported.pragma"],
   checkEq "pragmas: the frontend's inert pragmas are accepted silently"
     ((elabC "#pragma lean_cfront inert GCC diagnostic error \"-Wpadded\"\nint x;").2.toList.map (·.id)) [],
   check "pragmas: the linker keeps them"
     ((Link.link #[pp]).toOption.any fun q => q.pragmas.size == 3)]

/-- The operand types of the arguments converted into transparent unions:
each is the type of the values of the member GCC chooses. -/
def transparentTests : List TestCase :=
  let (p, d) := elabC ("typedef union { int *ip; void *v; } __attribute__((transparent_union)) IV;\n" ++
    "int iv(IV u);\n" ++
    "union bf { long n; unsigned x : 8; _Atomic(int) a; } __attribute__((transparent_union));\n" ++
    "int bx(union bf u);\n" ++
    "struct S { unsigned u8 : 8; } s;\n" ++
    "union lb { long l; _Bool b; } __attribute__((transparent_union));\n" ++
    "int tb(union lb u);\n" ++
    "unsigned char flag;\n" ++
    "void f(int k, char *cp) { iv((void *)&k); iv(&k); iv(cp); iv(0); bx((unsigned char)1); bx(s.u8);" ++
    " bx(3); tb(__atomic_test_and_set(&flag, 5)); }")
  let ops := (nodesOf p "f").filterMap fun e => match e.node with
    | .conv .toTransparentUnion x _ _ _ => some x
    | _ => none
  let intP : CType := .pointer (.ofType (.int .int))
  let voidP : CType := .pointer (.ofType .void)
  [checkEq "transparent unions: no errors" (errorIds d) [],
   -- `(void *)&k` takes the first pointer member that takes a `void *`,
   -- `ip`, not the `void *` member; a `char *` takes `v`; a null pointer
   -- constant the first pointer member; a bit-field of width 8 and an
   -- `unsigned char` the bit-field `x` (as `unsigned char`); an `int` the
   -- atomic member (as `int`); the builtin's `_Bool` the `_Bool` member.
   checkEq "transparent unions: the members chosen" (ops.map (·.ty.ty.erase))
     (#[intP, intP, voidP, intP, .int .uchar, .int .uchar, .int .int, .int .bool].map CType.erase),
   -- The builtin's own conversion to `_Bool` is its operand, unchanged.
   check "transparent unions: a builtin's conversion is kept"
     (ops[7]?.any fun x => x.node matches .conv .toBool ..)]

/-- The nodes of a function with the `fenvAccess` flag, and the
floating-point operations without it. -/
def fenvCounts (p : Program) (fn : String) : Nat × Nat :=
  let ns := nodesOf p fn
  (count ns (Elab.Fenv.flagged ·.node),
   count ns fun e => !Elab.Fenv.flagged e.node && Elab.Fenv.flagged (Elab.Fenv.flagNode e.ty e.node))

def fenvTests : List TestCase :=
  let src := "double a(double x, double y) { return x / y; }\n" ++
    "#pragma STDC FENV_ACCESS ON\n" ++
    "double b(double x) { return 1.0 / 3.0 + x; }\n" ++
    "double c(double x, int n) {\n{\n#pragma STDC FENV_ACCESS OFF\nx = x * n; }\nreturn x - n; }\n" ++
    "#pragma STDC FENV_ACCESS DEFAULT\n" ++
    "double d(double x) {\n#pragma STDC FENV_ACCESS ON\nreturn ({ x * 2.0; }) + (float)x; }\n" ++
    "double e(double x) { double r = ({\n#pragma STDC FENV_ACCESS ON\nx * 3.0; }); return r + x; }\n" ++
    "int f(double x) {\n#pragma STDC FENV_ACCESS ON\nstatic double s = 1.0 / 3.0;\n" ++
    "return x < s && (int)2.5 && __builtin_sqrt(x) > 0; }\n" ++
    "#pragma STDC FENV_ACCESS ON\n" ++
    "int g(int i) { return i + 1; }\n" ++
    "_Atomic double ad; _Atomic int ai;\n" ++
    "void h(double y) { ad += y; ai += 1; }\n" ++
    "float k(x, n) float x; short n; { return x; }\n"
  let (p, d) := elabC src
  let kps := ((p.functions.find? (·.name == "k")).bind (·.body)).map (·.params.map (·.fenvAccess))
  let divs := (nodesOf p "b").filter (·.node matches .arith .div ..)
  let s := p.globals.find? (·.name == "s")
  [checkEq "FENV_ACCESS: no errors" (errorIds d) [],
   checkEq "FENV_ACCESS: none before the pragma" (fenvCounts p "a") (0, 1),
   -- `1.0 / 3.0` is not folded in the scope.
   checkEq "FENV_ACCESS: at file scope, nothing folded" (fenvCounts p "b", divs.size) ((2, 0), 1),
   checkEq "FENV_ACCESS: OFF in a nested block" (fenvCounts p "c") (2, 2),
   checkEq "FENV_ACCESS: at the start of a body, with a statement expression" (fenvCounts p "d") (4, 0),
   checkEq "FENV_ACCESS: in a statement expression only" (fenvCounts p "e") (1, 1),
   -- The two comparisons, the square root and the conversion of `0` to
   -- `double`; `(int)2.5` is converted at translation time.
   checkEq "FENV_ACCESS: comparisons and sqrt" (fenvCounts p "f") (4, 0),
   checkEq "FENV_ACCESS: no floating operations" (fenvCounts p "g") (0, 0),
   -- The atomic compound assignment's operation, not the integer one.
   checkEq "FENV_ACCESS: an atomic floating compound assignment" (fenvCounts p "h") (1, 0),
   -- The conversion of the promoted argument of `x`, not of `n`.
   checkEq "FENV_ACCESS: a K&R float parameter" kps (some #[true, false]),
   -- A static initialiser is evaluated at translation time, to nearest.
   checkEq "FENV_ACCESS: a static initialiser is folded"
     ((s.bind (·.init)).map (·.flat)) (some #[.float64 0x3fd5555555555555]),
   -- The pragmas are kept, as any other (`Program.pragmas`, `Stmt.pragma`).
   checkEq "FENV_ACCESS: the file-scope pragmas are kept"
     (p.pragmas.map (·.text)).toList
     ["STDC FENV_ACCESS ON", "STDC FENV_ACCESS DEFAULT", "STDC FENV_ACCESS ON"],
   check "FENV_ACCESS: a body's pragma is a statement at its start"
     ((((p.functions.find? (·.name == "d")).bind (·.body)).map (·.body)).any fun
       | .block _ ss => (ss[0]?.any fun st => st matches Stmt.pragma ⟨"STDC FENV_ACCESS ON", _⟩)
       | _ => false)] ++
  -- `--emit=c` prints the pragmas from the flags, not also where they were
  -- written: once for each definition (not again for the pragma in the
  -- body of `c`), and its output is a fixed point.
  let emit (q : Program) : String := Emit.emitC Target.x86_64_linux Dialect.default q
  let occurrences (hay needle : String) : Nat := (hay.splitOn needle).length - 1
  let one := "#pragma STDC FENV_ACCESS ON\ndouble b(double x) { return x / 3.0; }\n" ++
    "double c(double x) {\n#pragma STDC FENV_ACCESS ON\nreturn x * 3.0; }\n"
  let o1 := emit (elabC one).1
  let o2 := emit (elabC o1).1
  -- (Each definition between its own ON and OFF.)
  [checkEq "FENV_ACCESS: printed once" (occurrences o1 "FENV_ACCESS ON", occurrences o1 "FENV_ACCESS OFF") (2, 2),
   check "FENV_ACCESS: the output is a fixed point" (o1 == o2)]

/-- Declaration points (C17 6.8p3, 6.7.9p10): every automatic object that
is not a variable length array has an `init` statement where it is
declared, with no steps when it has no initialiser; a block-scope `static`
object has none. -/
def declPointTests : List TestCase :=
  let src := "void f(int n) { int x; static int s; int v[n]; int (*q)[n]; int y = 1; struct E {} e = {}; " ++
    "for (int i; ; ) break; }"
  let (p, d) := elabC src
  let ss := ((body? p "f").map stmts).getD #[]
  let inits := ss.filterMap fun | .init n st => some (n, st.size) | _ => none
  let emit (q : Program) : String := Emit.emitC Target.x86_64_linux Dialect.default q
  let o1 := emit p
  [checkEq "declaration points: no errors" (errorIds d) [],
   checkEq "declaration points: the init statements and their step counts"
     inits.toList [("x", 0), ("q", 0), ("y", 1), ("e", 1), ("i", 0)],
   check "declaration points: q's follows its vmDecl"
     (ss.any fun
       | .block _ b => (List.range b.size).any fun k =>
           b[k]? == some (.vmDecl "q") && b[k + 1]? == some (.init "q" #[])
       | _ => false),
   check "declaration points: the checker accepts them" ((Check.checkWellTyped Target.x86_64_linux p).isOk),
   check "declaration points: --emit=c declares x where it was, and the output is a fixed point"
     (o1.contains "  struct E e;\n  int x;\n  __vla_bound_0 = n;" && o1.contains "for (int i;;)" &&
       emit (elabC o1).1 == o1) o1]

/-- The `--emit=decls` listing keeps the place of a declaration without an
initialiser that is not at the start of its block, so the round trip's
comparison (`tests/emitc/run.sh`) catches one moved to the start of its
block (above `again:` here, as in `tests/interp/ub/uninit_redeclared.c`),
where a backward `goto` no longer reaches it. -/
def declListingTests : List TestCase :=
  let src := "int f(void) { int n = 0; again:; int x; if (n++) return x; x = 7; goto again; }"
  let hoisted := "int f(void) { int n = 0; int x; again:; if (n++) return x; x = 7; goto again; }"
  let decls (q : Program) : String := Emit.Normal.decls Target.x86_64_linux q
  let p := (elabC src).1
  let out := (elabC (Emit.emitC Target.x86_64_linux Dialect.default p)).1
  [check "declaration listing: the --emit=c output lists as the original" (decls out == decls p)
     s!"{decls p}\n{decls out}",
   check "declaration listing: hoisting int x; above again: is caught" (decls (elabC hoisted).1 != decls p),
   check "declaration listing: x is listed after again:, one that no label precedes is not"
     (((decls p).splitOn "uninit").length == 2 &&
      ((decls (elabC "int f(void) { int x; x = 1; return x; }").1).splitOn "uninit").length == 1 &&
      ((decls (elabC "int f(int n) { n++; int x; x = n; return x; }").1).splitOn "uninit").length == 1)
     (decls p),
   (let p := (elabC "_Atomic float x; float v, e; void f(void) { __c11_atomic_store(&x, v, 0); __c11_atomic_compare_exchange_strong(&x, &e, v, 5, 5); }").1
    -- (`elabC` does not preprocess: the order macros are spelled out.)
    let txt := ((Emit.emitC Target.x86_64_linux Dialect.default p).replace "__ATOMIC_RELAXED" "0").replace
      "__ATOMIC_SEQ_CST" "5"
    let out := (elabC txt).1
    check "declaration listing: an _Atomic float store and compare-exchange, printed as generic builtins, list as the original"
      (decls out == decls p) s!"{decls p}\n{decls out}"),
   -- Issue #405 (Codex review): a lifted static `y.f.0` is listed by its
   -- base, `y`, but an internal object's dotted `asm` label whole.
   (let d := decls (elabC ("static int a __asm__(\"lab.first\") = 1; static int b __asm__(\"lab.second\") = 2;\n" ++
      "int f(void) { static int y = 3; return a + b + y; }")).1
    check "declaration listing: a generated object by its base, an asm label whole"
      ((d.splitOn "object lab_first#0 ").length == 2 && (d.splitOn "object lab_second#0 ").length == 2 &&
       (d.splitOn "object y#0 ").length == 2) d)]

/-- `sizeof *p` of a pointer `p` to a variable length array reads `p`
(#141, and for a pointer that is not volatile, decision 55, #219), and the
normalised listing of `--emit=c` round trips does not
equate different volatile accesses. -/
def vlaFixTests : List TestCase :=
  -- The `vlaSizeof` returned by `f`, if `src` elaborates without errors.
  let sizeOf? (src : String) : Option Expr :=
    let (p, ds) := elabC src
    if !(errorIds ds).isEmpty then none
    else (returned? p "f").bind fun e =>
      (exprNodes e).find? (·.node matches .vlaSizeof ..)
  -- Whether its operand is evaluated: a `(void)` comma before it.
  let evaluated (src : String) : Option Bool :=
    let (p, ds) := elabC src
    if !(errorIds ds).isEmpty || (sizeOf? src).isNone then none
    else (returned? p "f").map fun e => (exprNodes e).any fun x =>
        match x.node with
        | .comma a b => (a.node matches .conv .toVoid ..) && (b.node matches .vlaSizeof ..)
        | _ => false
  let decls (src : String) : String := Emit.Normal.decls Target.x86_64_linux (elabC src).1
  [checkEq "sizeof *p of a volatile pointer to a VLA evaluates *p"
     (evaluated "unsigned long f(int n, int (*volatile p)[n]) { return sizeof *p; }") (some true),
   checkEq "and sizeof (*p)[0] of one to a VLA of VLAs"
     (evaluated "unsigned long f(int n, int (*volatile p)[n][n]) { return sizeof (*p)[0]; }") (some true),
   -- (Decision 55, #219: the read of a named pointer is evaluated too.)
   checkEq "sizeof *p of a pointer to a volatile VLA evaluates *p (it reads p)"
     (evaluated "unsigned long f(int n, volatile int (*p)[n]) { return sizeof *p; }") (some true),
   checkEq "and of a plain pointer to a VLA"
     (evaluated "unsigned long f(int n, int (*p)[n]) { return sizeof *p; }") (some true),
   checkEq "nor of one through a null pointer, *(0 ? p : 0), --emit=c's form"
     (evaluated "unsigned long f(int n, int (*p)[n]) { return sizeof *(0 ? p : 0); }") (some false),
   (let d := decls "int f(int n, int (*p)[n]) { int (*volatile q)[sizeof *p / sizeof (*p)[0]] = p; return p == q; }"
    check "a volatile local initialised from a parameter is not listed as a volatile parameter"
      ((d.splitOn "v2 : volatile").length == 1 && (d.splitOn "volatile").length == 2) d),
   -- (A local initialised from a parameter that the body writes later is
   -- not the parameter: the two programs differ, #217 review.)
   (let src (r : String) := "int f(int n, _Atomic(int (*)[(n)]) p_in) { unsigned long __vla_bound_0; " ++
      "__vla_bound_0 = sizeof (*(0 ? p_in : 0)) / sizeof (*(*(0 ? p_in : 0))); " ++
      s!"_Atomic(int (*)[__vla_bound_0]) p = ((int (*)[__vla_bound_0])p_in); p_in = 0; return {r} != 0; }"
    let (dq, dp) := (decls (src "p"), decls (src "p_in"))
    check "a local initialised from a parameter written later is not listed as the parameter"
      (dq != dp) s!"{dq}\n{dp}"),
   (let src (r : String) := "int f(int n, int (*p)[n]) { int (*q)[sizeof *p / sizeof (*p)[0]] = p; " ++
      s!"p = 0; return {r} != 0; }"
    let (dq, dp) := (decls (src "q"), decls (src "p"))
    check "nor one of a plain pointer"
      (dq != dp) s!"{dq}\n{dp}")]

/-- Parameters keep their outermost array bound, with `static` (#148,
decision 37): a constant one directly, a variable one as the hidden bound
the entry sets. -/
def outerBoundTests : List TestCase :=
  let ok (q : Program) : Bool := (Check.checkWellTyped Target.x86_64_linux q).isOk
  let rt (q : Program) : Bool := (JsonCodec.roundTrip q).toOption.isSome
  let body? (q : Program) (fn : String) : Option FunctionBody :=
    (q.functions.find? (·.name == fn)).bind (·.body)
  -- Each parameter's outer bound, with a variable one as `"v"` when the
  -- entry (the leading statements of the body, `Elab.entrySetBounds`)
  -- sets it, and `"later"` when only the body after it does.
  let shape (q : Program) (fn : String) : List String :=
    match body? q fn with
    | none => []
    | some b =>
      let ss := match b.body with
        | .block _ ss => ss
        | s => #[s]
      let set := Elab.entrySetBounds (b.params.toList.map (·.var.name)) (ss.map TypedSource.Stmt.ofAst)
      let anywhere := Elab.VLA.boundsIn ss
      b.params.toList.map fun pa => match pa.outerBound with
        | none => "-"
        | some ob =>
          (if ob.static then "static " else "") ++ match ob.len with
            | .fixed n => toString n
            | .variable bn => if set.contains bn then "v" else if anywhere.contains bn then "later" else "unset"
            | _ => "?"
  let modParam (q : Program) (i : Nat) (f : Param → Param) : Program :=
    { q with functions := q.functions.map fun fd =>
      { fd with body := fd.body.map fun b => { b with params := b.params.modify i f } } }
  -- (The body's first statements, a selection and a variable length
  -- array, are not the entry.)
  let src := "int g(int n, int a[static 3], int b[const static 2][n], int c[static n], int *d,
      int e[n], int f[4], int h[]) {
      if (n > 9) return 0;
      int z[n];
      z[0] = 0;
      return a[0] + b[1][0] + c[0] + *d + e[0] + f[0] + h[0] + z[0];
    }"
  let (s, sds) := elabC src
  let again := (elabC (Emit.emitC Target.x86_64_linux Dialect.default s)).1
  let gs := ["-", "static 3", "static 2", "static v", "-", "v", "4", "-"]
  [checkEq "array parameters elaborate" (errorIds sds) [],
   checkEq "their outermost bounds are kept, a variable one set on entry" (shape s "g") gs,
   checkEq "a side-effect-free variable bound is set on entry too (6.7.6.2p5)"
     (shape (elabC "void f(int n, int a[n]) {}").1 "f") ["-", "v"],
   checkEq "and an old-style definition's"
     (shape (elabC "int f(n, a, b) int n; int a[n]; int b[2]; { return 0; }").1 "f") ["-", "v", "2"],
   checkEq "a typeof operand's own bound is the parameter's; another parameter's is not"
     (shape (elabC "int f(int n, void *p, __typeof__ (*(int (*)[n++])p) a, int (*q)[n], __typeof__ (*q) b) { return 0; }").1 "f")
     ["-", "-", "v", "-", "-"],
   check "the checker accepts them" (ok s),
   check "and the JSON round trip keeps them" (rt s),
   check "static on a parameter that is not a pointer (must fail)"
     (!ok (modParam s 0 ({ · with outerBound := some { len := .fixed 1, static := true } }))),
   (let (v, _) := elabC "int h(void *v, int (*fp)(void), int n, int (*r)[n]) { return 0; }"
    let withMin (i : Nat) : Program := modParam v i ({ · with outerBound := some { len := .fixed 1, static := true } })
    check "static on a pointer to void or to a function (must fail), not on one to a VLA"
      (ok v && !ok (withMin 0) && !ok (withMin 1) && ok (withMin 3))),
   checkEq "--emit=c prints them, and elaborates to them again" (shape again "g") gs,
   check "which the checker accepts" (ok again),
   (let src := "int k(int n, int m, void *p, int a[sizeof (__typeof__ (*(int (*)[n++])p)[m++])],
        __typeof__ (*(int (*)[n++])p) b, int c[n]) { return n; }"
    let (v, _) := elabC src
    let w := (elabC (Emit.emitC Target.x86_64_linux Dialect.default v)).1
    check "outer bounds --emit=c sets in the body are linked again, and checked"
      (shape v "k" == ["-", "-", "-", "v", "v", "v"] && shape w "k" == shape v "k" && ok v && ok w)),
   -- The link (decision 37): a variable bound the entry sets.
   (let withLen (i : Nat) (len : ArrayLen) : Program :=
      modParam s i (fun pa => { pa with outerBound := pa.outerBound.map ({ · with len }) })
    check "a variable bound not set at all, or incomplete (must fail)"
      (!ok (withLen 3 (.variable "__nope")) && !ok (withLen 5 .incomplete) && !ok (withLen 6 .unspecified))),
   (let (v, _) := elabC "int h(int n, int *a) { if (n > 5) return 0; int b[n]; return a[0] + b[0]; }"
    -- `b`'s bound, set by the body after its entry (the leading `vlaBound`
    -- and expression statements, `bodyEntryBounds`).
    let later : Option String := ((body? v "h").bind fun b => b.locals.find? (·.name.startsWith "__vla_bound")).map (·.name)
    let withBound (bn : String) := modParam v 1 ({ · with outerBound := some { len := .variable bn } })
    check "a bound set in the body, not by its entry (must fail), nor on an int (must fail)"
      (ok v && later.isSome && !ok (withBound (later.getD "")) &&
        !ok (modParam v 0 ({ · with outerBound := some { len := .fixed 2 } })))),
   (let (v, _) := elabC "void k(int n, int a[n]) {}"
    check "the entry's own bound is accepted, another parameter's not set by the entry is not"
      (ok v && !ok (modParam v 1 (fun pa => { pa with outerBound := pa.outerBound.map ({ · with len := .variable "n" }) })))),
   (let (v, _) := elabC "int h(int n, int *a) { int m; m = 2; int b[m]; return a[0] + b[0]; }"
    let bm : Option String := ((body? v "h").bind fun b => b.locals.find? (·.name.startsWith "__vla_bound")).map (·.name)
    check "a bound set from a body local after the entry (must fail)"
      (ok v && bm.isSome && !ok (modParam v 1 ({ · with outerBound := some { len := .variable (bm.getD "") } })))),
   (let (v, _) := elabC "int h(void *v, int (*fp)(void)) { return 0; }"
    check "an outer bound on a pointer to void or to a function, without static (must fail)"
      (ok v && !ok (modParam v 0 ({ · with outerBound := some { len := .fixed 1 } })) &&
        !ok (modParam v 1 ({ · with outerBound := some { len := .fixed 1 } }))))]

/-- A step as `s`, `z` or `t` (store, zero, string) followed by its path,
member and element indices joined by dots. -/
def stepShape (st : InitStep) : String :=
  let path (p : Array SubobjectStep) := ".".intercalate (p.toList.map fun
    | .member _ i => s!"m{i}"
    | .element i => toString i)
  match st with
  | .store p _ => "s" ++ path p
  | .zero p => "z" ++ path p
  | .string p .. => "t" ++ path p

def shapes (src fn name : String) : List String :=
  (initOf (elabC src).1 fn name).toList.map stepShape

/-- The exit status of `main` in the interpreter's observations. -/
def exits (src : String) : List String :=
  let (p, _) := elabC src
  (Interp.run p Target.x86_64_linux {}).observations.toList.map (·.outcome.render)

/-- Initialisation steps are in initialiser-list order (C11 6.7.9p19,
issue #166). -/
def initOrderTests : List TestCase :=
  [checkEq "list order: designators against layout"
     (shapes "void f(void) { int a[2] = { [1] = 2, [0] = 1 }; }" "f" "a") ["s1", "s0"],
   checkEq "list order: a volatile object"
     (shapes "void f(void) { volatile int v[2] = { [1] = 1, [0] = 2 }; }" "f" "v") ["s1", "s0"],
   checkEq "list order: a zero step follows the explicit step before it in layout"
     (shapes "void f(void) { int b[3] = { [2] = 3, [0] = 1 }; }" "f" "b") ["s2", "s0", "z1"],
   checkEq "list order: a zero step with no explicit step before it comes first"
     (shapes "void f(void) { int c[4] = { [3] = 1, [1] = 2 }; }" "f" "c") ["z0", "s3", "s1", "z2"],
   checkEq "list order: positional elements continue after a designator"
     (shapes "void f(void) { int c[4] = { [2] = 1, 2, [0] = 3 }; }" "f" "c") ["s2", "s3", "s0", "z1"],
   checkEq "list order: nested designators"
     (shapes "struct P { int x, y; }; struct Q { struct P p; int z; };
              void f(void) { struct Q q = { .z = 1, .p.y = 2, .p.x = 3 }; }" "f" "q")
     ["sm1", "sm0.m1", "sm0.m0"],
   checkEq "list order: a nested list after a later member"
     (shapes "struct P { int x, y; }; struct Q { struct P p; int z; };
              void f(void) { struct Q q = { .z = 5, .p = { .y = 1 } }; }" "f" "q")
     ["zm0.m0", "sm1", "sm0.m1"],
   checkEq "list order: an overridden initialiser has no step"
     (shapes "int g(void); void f(void) { int a[3] = { [0] = g(), [2] = 1, [0] = 2 }; }" "f" "a")
     ["s2", "s0", "z1"],
   checkEq "list order: the elements of a range together, in layout order"
     (shapes "void f(void) { int a[5] = { [4] = 1, [0 ... 2] = 2, [1] = 3 }; }" "f" "a")
     ["s4", "s0", "s2", "z3", "s1"],
   checkEq "list order: a string literal"
     (shapes "struct S { int n; char s[4]; }; void f(void) { struct S x = { .s = \"ab\", .n = 1 }; }"
       "f" "x") ["tm1", "sm0"],
   checkEq "list order: an array from a string, partly overridden"
     (shapes "struct S { char s[4]; }; void f(void) { struct S x = { .s = \"abc\", .s[1] = 'x' }; }"
       "f" "x") ["sm0.0", "sm0.2", "sm0.3", "sm0.1"],
   checkEq "list order: a union"
     (shapes "union U { int i; char c; }; void f(void) { union U u = { .c = 1, .i = 2 }; }" "f" "u")
     ["sm0"],
   checkEq "list order: a compound literal"
     ((nodesOf (elabC "int *f(void) { return (int[3]){ [2] = 1, [0] = 2 }; }").1 "f").toList.filterMap
       fun e => match e.node with
         | .compoundLit _ steps => some (steps.toList.map stepShape)
         | _ => none) [["s2", "s0", "z1"]],
   -- The order of the stores is observable only through volatile
   -- accesses: the values are evaluated before the stores, which write
   -- disjoint subobjects. So the order is checked on the steps: sorted back
   -- into layout order (by path), they differ.
   check "list order: not layout order, for a volatile object"
     (let got := shapes "void f(void) { volatile int v[3] = { [2] = 1, [0] = 2, [1] = 3 }; }" "f" "v"
      got == ["s2", "s0", "s1"] && got.mergeSort (· ≤ ·) != got),
   checkEq "list order: explicit empty braces are at their place (C23)"
     (shapes "void f(void) { volatile int a[3] = { [1] = 1, [0] = 2, [2] = {} }; }" "f" "a")
     ["s1", "s0", "z2"],
   checkEq "list order: empty braces then an implicit zero"
     (shapes "struct P { int x, y; }; void f(void) { struct P p[2] = { [1] = {}, [0].y = 1 }; }" "f" "p")
     ["z0.m0", "z1", "s0.m1"],
   -- Each value is evaluated at its own step, after the stores before it
   -- (decision 56): a value that names the object stays in its step, and
   -- the body has no temporary for it.
   (let src := "int f(void) { int a[2] = { [1] = 1, [0] = (a[1] = 9, 2) }; return a[1]; }"
    let locals := ((((elabC src).1.functions.find? (·.name == "f")).bind (·.body)).map (·.locals.map (·.name))).getD #[]
    checkEq "a value naming the object stays in its step"
      (shapes src "f" "a", locals.toList) (["s1", "s0"], ["a"])),
   checkEq "a value naming the object, in the interpreter: after the store before it"
     (exits "int main(void) { int a[2] = { [1] = 1, [0] = (a[1] = 9, 2) }; return a[1]; }")
     ["exit 9"],
   checkEq "a value reading the object, in the interpreter: an earlier step's store"
     (exits "int main(void) { int a[2] = { 1, a[0] }; return a[1]; }")
     ["exit 1"],
   checkEq "a value writing the object, in the interpreter: after the zero step before it"
     (exits "int main(void) { int a[3] = { [0] = 1, [2] = (a[1] = 9, 2) }; return a[1]; }")
     ["exit 9"],
   checkEq "a value naming the object in a for clause, in the interpreter"
     (exits "int main(void) { int r = 5;
               for (int b[2] = { [1] = 1, [0] = (b[1] = 7, 2) }; b[1] == 1; b[1] = 0) r = b[1];
               return r; }")
     ["exit 5"],
   checkEq "values with effects are evaluated in step order only, in the interpreter"
     (exits "int main(void) { int i = 0; int a[2] = { i++, i++ }; return a[0] * 10 + a[1]; }")
     ["exit 1"],
   checkEq "a nested aggregate reads its earlier members, in the interpreter"
     (exits "struct P { int x, y; }; struct Q { struct P p; int a[2]; int z; };
             int main(void) { struct Q q = { { 1, q.p.x + 1 }, { q.p.y * 10, q.a[0] + 1 }, q.a[1] + q.p.x };
               return q.p.y * 100 + q.a[1] - q.z; }")
     ["exit 199"],
   -- The example of issue #166: `a[1]`'s initialiser writes 9 into `a[0]`,
   -- whose own initialisation, later in the list, gives it 1.
   checkEq "list order in the interpreter: the issue's example"
     (exits "int main(void) { int a[2] = { [1] = (a[0] = 9, 2), [0] = 1 }; return a[0]; }")
     ["exit 1"],
   checkEq "list order in the interpreter: a range temporary is assigned first"
     (exits "int i; int main(void) { int a[4] = { [3] = 7, [0 ... 2] = ++i, [0] = 5 };
               return a[0] * 32 + a[1] * 16 + a[2] * 8 + a[3] - 7 + i; }")
     ["exit 185"]]

/-- Labels on the same statement (`A: B: s`) share one address in the
interpreter (docs/INTERP.md, *Labels as values*). That is the
interpreter's choice: label addresses are a GNU extension, which does not
promise that stacked labels have one address, and GCC's choice varies with
version and flags, so tests/interp/progs cannot compare against GCC here. -/
def labelTests : List TestCase :=
  [checkEq "stacked labels share one address"
     (exits "int main(void) { void *volatile a = &&A, *volatile b = &&B, *volatile c = &&C;
               int r = (a == b) * 2 + (a == c); goto *b; A: B: r += 4; C: return r; }")
     ["exit 6"]]

/-- The outcome kinds of the interpreter's observations (`ub REASON`,
`abort`, `exit N`), without locations and messages. -/
def outcomeKinds (src : String) : List String :=
  (exits src).map fun o => " ".intercalate ((o.splitOn " ").take 2)

/-- A `__builtin_trap` unsequenced with a call of a pure function that
stops with undefined behaviour: both orders are explored, so both
outcomes are observed (issue #241). -/
def trapOrderTests : List TestCase :=
  [checkEq "a trap and a pure function returning a missing value"
     (outcomeKinds "int f(int x) { if (x) return 1; }
       int g(void) { return f(0); }
       int main(void) { return g() + (__builtin_trap(), 0); }")
     ["ub no-return-value", "abort"],
   checkEq "a trap and a pure function that overflows"
     (outcomeKinds "int g(void) { int x = 2147483647; return x + 1; }
       int main(void) { return g() + (__builtin_trap(), 0); }")
     ["ub signed-overflow", "abort"]]

/-- The round trip of `src` in the dialect `std`: the output elaborates
without errors to the same declarations and bodies, and is a fixed point. -/
def roundTripChecks (what src : String) (std : String := "gnu17") : List TestCase :=
  let d := (Dialect.parse? std).getD Dialect.default
  let (p, ds) := elabC src std
  let out := Emit.emitC Target.x86_64_linux d p
  let (p2, ds2) := elabC out std
  [checkEq s!"{what}: no errors" (errorIds ds) [],
   checkEq s!"{what}: the output elaborates without errors" (errorIds ds2) [],
   checkEq s!"{what}: to the same declarations and bodies" (Emit.Normal.decls Target.x86_64_linux p2)
     (Emit.Normal.decls Target.x86_64_linux p),
   checkEq s!"{what}: as a fixed point" (Emit.emitC Target.x86_64_linux d p2) out]

/-- Regressions from the review of the generated names (Codex, #258). (A
pragma's U+0001 characters: tests/cli/run.sh.) -/
def regressions : List TestCase :=
  let chainFrom (pre base : String) (d : Nat) : String :=
    s!"typedef {base}{pre}0;\n" ++
      String.join ((List.range d).map fun i => s!"typedef {pre}{i} (*{pre}{i + 1})({pre}{i});\n")
  let has (t s : String) : Bool := (t.splitOn s).length > 1
  -- Two types whose 128-bit hashes are equal (the two halves of
  -- `Info.classHex` come from one 64-bit node key): a volatile pointer to
  -- `A`, and an array of 2124182947206603992 `A`; each is given its own
  -- class (`TypeNames.samePrint`), and `q` is not printed as a pointer to a
  -- pointer.
  let coll := "typedef int T0;\n" ++
    String.join ((List.range 11).map fun i => s!"typedef T{i} (*T{i + 1})(T{i});\n") ++
    "typedef T11 A[0];\nA *volatile p;\nA (*q)[2124182947206603992UL];\n"
  let outC := Emit.emitC Target.x86_64_linux Dialect.default (elabC coll).1
  let dC := Emit.Normal.decls Target.x86_64_linux (elabC coll).1
  -- In a strict dialect, a typedef that spells an array of zero elements
  -- (here under pointers and in parameters) gets `__extension__`, as the
  -- declaration it is taken out of had; and so does a declaration whose
  -- type has one only under a pointer or in a parameter.
  let ext := "__extension__ typedef int (*T0)[0];\n" ++
    String.join ((List.range 9).map fun i => s!"typedef T{i} (*T{i + 1})(T{i});\n") ++
    "__extension__ T9 x[0];\n__extension__ int (*p)[0];\n__extension__ int (*f)(int (*)[0]);\n"
  let outE := Emit.emitC Target.x86_64_linux { std := .c17, gnu := false } (elabC ext "c17").1
  -- The sorting keys of the composites the listing does not reach do not
  -- depend on the numbers of the composites in the table, which the output
  -- changes (the anonymous member is defined in its structure, after the
  -- forward declarations).
  let keys := "struct Outer { int k; struct { int a; }; };\nstruct A; struct B;\n" ++
    chainFrom "A" "struct A *" 9 ++ chainFrom "B" "struct B *" 9 ++
    "struct U1 { A9 m; };\nstruct U2 { B9 m; };\nstruct A { int x; };\nstruct B { long y; };\nstruct Outer o;\n"
  roundTripChecks "a hash shared by two types" coll ++
  [check "each is printed as itself" (has outC "__lcf_t13[2124182947206603992];" && has dC "[2124182947206603992]") outC] ++
  roundTripChecks "zero-length arrays under pointers, strict" ext "c17" ++
  [check "the typedef spelling them has __extension__" (has outE "__extension__ typedef int (*") outE,
   check "and the declarations" (has outE "__extension__ int (*p)[0];" && has outE "__extension__ int (*f)(int (*)[0]);") outE] ++
  roundTripChecks "unreached composites naming large types" keys

/-- Generated type names (#258, docs/AST.md, *Generated type names*): a type
of more than `TypeNames.limit` nodes as a tree is printed by a generated
name, `--emit=c`'s `typedef ... __lcf_tN;` and `--emit=decls`' `Tk`, so
that the output of a chain of typedefs of function types, exponentially
larger as a tree than in memory, stays linear in the input. -/
def typeNameTests : List TestCase :=
  let chain (d : Nat) (f : String) : String :=
    s!"void {f}(void) \{\n  typedef int T0;\n" ++
      String.join ((List.range d).map fun i => s!"  typedef T{i} (*T{i + 1})(T{i});\n") ++
      s!"  T{d} x; (void)x;\n}\n"
  -- The fixture of tests/embed (`c/src/chains.c`): two blocks build equal
  -- types separately, 2^40 nodes as trees.
  let src := chain 40 "f0" ++ chain 40 "f1"
  let (p, ds) := elabC src
  let out := Emit.emitC Target.x86_64_linux Dialect.default p
  let (p2, ds2) := elabC out
  let has (t s : String) : Bool := (t.splitOn s).length > 1
  let d1 := Emit.Normal.decls Target.x86_64_linux p
  -- A name the program declares is not generated.
  let taken := "int __lcf_t1;\n" ++ chain 12 "g"
  let (pt, _) := elabC taken
  let outT := Emit.emitC Target.x86_64_linux Dialect.default pt
  -- Below the limit, types are printed in full.
  let small := chain 6 "h"
  let outS := Emit.emitC Target.x86_64_linux Dialect.default (elabC small).1
  -- Arrays of them (qualified), members, parameters and casts, at file
  -- scope.
  let wide := String.join ((List.range 12).map fun i =>
      if i == 0 then "typedef int T0;\n" else s!"typedef T{i - 1} (*T{i})(T{i - 1});\n") ++
    "typedef const T11 A[3];\nstruct S { A a; T11 (*m)(T11); int n; };\nstruct S s;\n" ++
    "T11 h(T11 x, A *y) { return (T11)(void *)x; }\nA *q = 0;\n"
  let (pw, dsw) := elabC wide
  let outW := Emit.emitC Target.x86_64_linux Dialect.default pw
  let (pw2, dsw2) := elabC outW
  [checkEq "no errors" (errorIds ds) [],
   check "the output is linear in the input" (out.length < 20000) s!"{out.length} characters",
   check "with generated typedefs" (has out "typedef " && has out "__lcf_t1 *__lcf_t2;") out,
   checkEq "the output elaborates without errors" (errorIds ds2) [],
   checkEq "to the same declarations and bodies" (Emit.Normal.decls Target.x86_64_linux p2) d1,
   checkEq "and is a fixed point" (Emit.emitC Target.x86_64_linux Dialect.default p2) out,
   check "--emit=decls is linear too, with one definition per type" (d1.length < 20000 && has d1 "\ntype T1 = ") d1,
   check "a generated name skips the names the program declares" (has outT "__lcf_t2" && !has outT "typedef int (*(*__lcf_t1") outT,
   check "types of at most the limit's nodes are printed in full" (!has outS "__lcf_t") outS,
   checkEq "file-scope uses: no errors" (errorIds dsw) [],
   check "a member's type is defined before its structure"
     (match (outW.splitOn "struct S {") with
      | [before, _] => has before "typedef "
      | _ => false) outW,
   checkEq "and elaborate again without errors" (errorIds dsw2) [],
   checkEq "to the same declarations" (Emit.Normal.decls Target.x86_64_linux pw2)
     (Emit.Normal.decls Target.x86_64_linux pw),
   checkEq "as a fixed point" (Emit.emitC Target.x86_64_linux Dialect.default pw2) outW] ++
  regressions

/-- The expression of the `return` statement of `fn`. -/
def retOf (p : Program) (fn : String) : Option Expr := do
  let b ← body? p fn
  (stmts b).findSome? fun
    | .ret (some e) => some e
    | _ => none

/-- A null pointer constant converts to another pointer type by
`nullToPointer` (C17 6.3.2.3p3), in a comparison, a cast and a conditional
as by assignment; the other operand is not converted (#327). -/
def nullPointerTests : List TestCase :=
  let ok (q : Program) : Bool := (Check.checkWellTyped Target.x86_64_linux q).isOk
  let src := "typedef int (*F)(int);
    F p; int *ip; const void *cvp; void *vp; int c;
    int f1(void) { return p == (void *)0; }
    int f2(void) { return (void *)0 != p; }
    F f3(void) { return (F)(void *)0; }
    F f4(void) { return c ? p : (void *)0; }
    F f5(void) { return c ? (void *)0 : p; }
    int g1(void) { return ip == (void *)0; }
    int g2(void) { return (void *)0 != ip; }
    int *g3(void) { return (int *)(void *)0; }
    int *g4(void) { return c ? ip : (void *)0; }
    int *g5(void) { return c ? (void *)0 : ip; }
    const void *h1(void) { return c ? cvp : (void *)0; }
    const void *h2(void) { return (const void *)(void *)0; }
    int h3(void) { return vp == (void *)0; }
    int h4(void) { return (void *)0 == cvp; }
    int h5(void) { const void *q = (void *)0; return q == 0; }
    static F sf = (F)(void *)0;
    static int *sip = (int *)(void *)0;
    int main(void) {
      return f1() + f2() + (f3() == 0) + (f4() == 0) + (f5() == 0) + g1() + g2() + !g3() + !g4() + !g5()
        + !h1() + !h2() + h3() + h4() + h5() + (sf == 0) + (sip == 0) - 15;
    }"
  let (pr, ds) := elabC src
  let fT : CType := match pr.globals.find? (·.name == "p") with
    | some g => g.type.ty
    | none => .void
  let intP : CType := .pointer (.ofType (.int .int))
  let cvoidP : CType := .pointer (.mk .void { const := true } none)
  -- `nullToPointer` of `(void *)0` at `t`, with the cast flag `c`.
  let nullAt (t : CType) (c : Bool) (e : Expr) : Bool :=
    match e.node with
    | .conv .nullToPointer x c' _ _ =>
      c' == c && e.ty.ty.same t && x.ty.ty.same (.pointer (.ofType .void)) &&
        (x.node matches .conv .nullToPointer (.mk (.intConst 0) ..) true _ _)
    | _ => false
  -- The value of a named pointer, not converted.
  let read (t : CType) (e : Expr) : Bool := (e.node matches .conv .lvalue ..) && e.ty.ty.same t
  let cmp (fn : String) (l r : Expr → Bool) : Bool :=
    match retOf pr fn with
    | some (.mk (.cmp _ .pointer a b _) ..) => l a && r b
    | _ => false
  let cond (fn : String) (l r : Expr → Bool) : Bool :=
    match retOf pr fn with
    | some (.mk (.cond _ a b) ..) => l a && r b
    | _ => false
  let ret (fn : String) (f : Expr → Bool) : Bool := ((retOf pr fn).map f).getD false
  let ptrToPtr := count (pr.functions.flatMap fun f =>
      ((f.body.map (·.body)).map stmtNodes).getD #[]) fun e => e.node matches .conv .pointerToPointer ..
  let out := Emit.emitC Target.x86_64_linux Dialect.default pr
  let (pr2, ds2) := elabC out
  let flat (q : Program) (n : String) := ((q.globals.find? (·.name == n)).bind (·.init)).map (·.flat)
  [checkEq "no errors" (errorIds ds) [],
   check "the checker accepts it" (ok pr),
   check "F is a function pointer" (fT matches .pointer (.mk (.function _) ..)),
   check "p == (void *)0: the constant converts to F, p is not converted"
     (cmp "f1" (read fT) (nullAt fT false)),
   check "(void *)0 != p: likewise" (cmp "f2" (nullAt fT false) (read fT)),
   check "(F)(void *)0 is a cast by nullToPointer" (ret "f3" (nullAt fT true)),
   check "c ? p : (void *)0" (cond "f4" (read fT) (nullAt fT false)),
   check "c ? (void *)0 : p" (cond "f5" (nullAt fT false) (read fT)),
   check "ip == (void *)0" (cmp "g1" (read intP) (nullAt intP false)),
   check "(void *)0 != ip" (cmp "g2" (nullAt intP false) (read intP)),
   check "(int *)(void *)0" (ret "g3" (nullAt intP true)),
   check "c ? ip : (void *)0" (cond "g4" (read intP) (nullAt intP false)),
   check "c ? (void *)0 : ip" (cond "g5" (nullAt intP false) (read intP)),
   check "c ? cvp : (void *)0, to a differently qualified void *"
     (cond "h1" (read cvoidP) (nullAt cvoidP false)),
   check "(const void *)(void *)0" (ret "h2" (nullAt cvoidP true)),
   check "vp == (void *)0 converts nothing"
     (cmp "h3" (read (.pointer (.ofType .void))) (fun e => e.node matches .conv .nullToPointer (.mk (.intConst 0) ..) true _ _)),
   check "(void *)0 == cvp" (cmp "h4" (nullAt cvoidP false) (read cvoidP)),
   check "const void *q = (void *)0"
     (match ((initOf pr "h5" "q")[0]? : Option InitStep) with
      | some (.store _ v) => nullAt cvoidP false v
      | _ => false),
   checkEq "no pointerToPointer conversion" ptrToPtr 0,
   checkEq "static F sf = (F)(void *)0 is a null pointer" (flat pr "sf") (some #[.zeros 8]),
   checkEq "and static int *sip = (int *)(void *)0" (flat pr "sip") (some #[.zeros 8]),
   checkEq "the interpreter runs it" (exits src) ["exit 0"],
   checkEq "--emit=c output elaborates without errors" (errorIds ds2) [],
   check "and the checker accepts it" (ok pr2),
   checkEq "and runs the same" ((Interp.run pr2 Target.x86_64_linux {}).observations.toList.map (·.outcome.render))
     ["exit 0"],
   checkEq "as a fixed point" (Emit.emitC Target.x86_64_linux Dialect.default pr2) out,
   check "the JSON round trip" ((JsonCodec.roundTrip pr).toOption.isSome)] ++
  -- `--emit=c` prints the implicit conversion as the bare constant: a cast
  -- would read a bound that only the other operand sets, or name an array
  -- type that the output completes before the comparison.
  let roundTrip (name src : String) (want : List String) : List TestCase :=
    let (q, dq) := elabC src
    let o := Emit.emitC Target.x86_64_linux Dialect.default q
    let (q2, dq2) := elabC o
    [checkEq s!"{name}: no errors" (errorIds dq ++ errorIds dq2) [],
     check s!"{name}: the constant is printed bare" (want.all fun w => (o.splitOn w).length > 1) o,
     checkEq s!"{name}: the same declarations" (Emit.Normal.decls Target.x86_64_linux q2)
       (Emit.Normal.decls Target.x86_64_linux q),
     checkEq s!"{name}: a fixed point" (Emit.emitC Target.x86_64_linux Dialect.default q2) o]
  roundTrip "a bound the other operand sets"
    "int f(int n) { return (void *)0 != (int (*)[n++])0; } int g(int n) { return (int (*)[n++])0 == (void *)0; }"
    ["return ((void *)0) != (", "== ((void *)0);"] ++
  roundTrip "an array type completed later"
    "extern int a[]; int f(void) { return (void *)0 == &a; } int g(int c) { return (c ? &a : (void *)0) != 0; } int a[2];"
    ["return ((void *)0) == (&a);", ": ((void *)0)) != 0;"]

/-- The composite behind `__builtin_va_list` (`Elab.vaListComposite`, entry
0 of every composite table) is the composite of the written-out structure,
apart from the tag (#420): on x86-64 System V's `__va_list_tag`, on AArch64
AAPCS64's `__va_list`. The members are compared exactly, `align` included,
but for `declRange`, the source range of the written-out declaration. -/
def vaListCompositeTests : List TestCase :=
  let case (tg : Target) (src : String) : List TestCase :=
    let (p, ds) := elabC src "gnu17" tg
    let (c, _) := Elab.vaListComposite tg
    let w? := p.composites[1]?
    let ms := (w?.map (·.members.map ({ · with declRange := none }))).getD #[]
    [checkEq s!"{tg.name}: the written-out va_list structure: no errors" (errorIds ds) [],
     checkEq s!"{tg.name}: va_list members as written out" c.members ms,
     checkEq s!"{tg.name}: va_list member alignments" (c.members.map (·.align))
       (ms.map (·.align)),
     checkEq s!"{tg.name}: va_list composite as written out, apart from the tag"
       (some { c with tag := none })
       (w?.map ({ · with tag := none, members := ms, defRange := none }))]
  case .x86_64_linux
    "struct s { unsigned gp_offset, fp_offset; void *overflow_arg_area, *reg_save_area; };" ++
  case .aarch64_linux
    "struct s { void *__stack, *__gr_top, *__vr_top; int __gr_offs, __vr_offs; };" ++
  [checkEq "x86-64: va_list member alignments" ((Elab.vaListComposite .x86_64_linux).1.members.map (·.align))
     #[4, 4, 8, 8],
   checkEq "aarch64-linux: va_list member alignments"
     ((Elab.vaListComposite .aarch64_linux).1.members.map (·.align)) #[8, 8, 8, 4, 4]]

/-- Pointers to character types of different signedness converted as if by
assignment (#418): accepted with `conv.char-pointer-sign`, and converted by
the node the cast to the target type gives. The two sources differ only in
the casts, written in the second where the first has spaces, so the
positions agree and the programs are equal. -/
def charSignTests : List TestCase :=
  let ok (q : Program) : Bool := (Check.checkWellTyped Target.x86_64_linux q).isOk
  let src (cast : String → String) : String :=
    "typedef unsigned char byte; struct S { int n; byte *p; signed char *q[1]; };\n" ++
    s!"char buf[4]; static unsigned char *gp = {cast "unsigned char *"}buf;\n" ++
    s!"static struct S gs = \{ 1, {cast "byte *"}&buf[1], \{ {cast "signed char *"}buf } };\n" ++
    "int sprintf(char *, const char *, ...);\n" ++
    s!"byte *f(char *c, byte *b, struct S *s, unsigned char *u) \{ b = {cast "byte *"}c; " ++
    s!"sprintf({cast "char *"}u, \"%d\", 1); " ++
    s!"struct S t = \{ 1, {cast "byte *"}c, \{ {cast "signed char *"}c } }; *s = t; " ++
    s!"static signed char *w = {cast "signed char *"}buf; (void)w; (void)gp; (void)gs; " ++
    s!"return {cast "byte *"}c; }"
  let (pi, dsi) := elabC (src fun t => String.mk (List.replicate (t.length + 2) ' '))
  let (pc, dsc) := elabC (src fun t => "(" ++ t ++ ")")
  let casts (q : Program) := count (nodesOf q "f") fun e => e.node matches .conv .pointerToPointer _ true _ _
  let out := Emit.emitC Target.x86_64_linux Dialect.default pi
  let (p2, ds2) := elabC out
  let (pv, dsv) := elabC
    "int printf(const char *, ...); int g(); void f(unsigned char *u) { printf(\"%s\", u); g(u); }"
  [checkEq "no errors" (errorIds dsi) [],
   checkEq "one warning for each conversion" (warningIds dsi) (List.replicate 9 "conv.char-pointer-sign"),
   checkEq "none with the casts" (warningIds dsc ++ errorIds dsc) [],
   check "the checker accepts it" (ok pi),
   checkEq "each conversion in the body is a pointerToPointer with fromCast" (casts pi) 5,
   check "the function is the one with the casts" (pi.functions == pc.functions),
   check "the static initialisers are those with the casts (address constants)"
     (pi.globals == pc.globals),
   check "the program is the one with the casts" (pi == pc),
   checkEq "--emit=c: elaborates without diagnostics" (warningIds ds2 ++ errorIds ds2) [],
   check "--emit=c: a fixed point" (Emit.emitC Target.x86_64_linux Dialect.default p2 == out),
   checkEq "variadic and unprototyped arguments: no diagnostic" (warningIds dsv ++ errorIds dsv) [],
   checkEq "variadic and unprototyped arguments: no conversion but the format string's"
     (count (nodesOf pv "f") fun e => e.node matches .conv .pointerToPointer ..) 1,
   checkEq "variadic and unprototyped arguments: no cast"
     (count (nodesOf pv "f") fun e => e.node matches .conv .pointerToPointer _ true _ _) 0,
   checkEq "_Generic matches by compatibility (C17)"
     (errorIds (elabC "int f(char *c) { return _Generic(c, unsigned char *: 1, signed char *: 2); }").2)
     ["expr.generic-no-match"],
   check "redeclarations keep the C17 compatibility (composite types)"
     ((errorIds (elabC "void h(char *); void h(unsigned char *);").2 != []) &&
      (errorIds (elabC "extern char *x; extern signed char *x;").2 != [])),
   checkEq "a compound assignment is not an assignment conversion"
     (errorIds (elabC "void f(char *c, unsigned char *u) { u += c - u; }").2) ["expr.pointer-diff"],
   checkEq "the value argument of an atomic builtin keeps the C17 rule"
     (errorIds (elabC "void f(char *c) { _Atomic(unsigned char *) a; __c11_atomic_store(&a, c, 5); }").2)
     ["conv.incompatible-pointer"]]

def suites : List (String × List TestCase) :=
  [("initialiser-list order", initOrderTests), ("trap order", trapOrderTests),
   ("labels as values", labelTests),
   ("GNU range initialisers", rangeTests), ("compound assignment", compoundTests),
   ("case ranges", caseRangeTests), ("statement expressions", stmtExprTests), ("statement expression trailing items", stmtExprTrailTests),
   ("enum arguments", enumArgTests),
   ("array bounds from initialisers", boundTests), ("__func__", funcTests),
   ("symbols", symbolTests), ("miscellaneous", miscTests), ("sparse initialisers", sparseTests),
   ("named constants", constexprTests), ("constexpr bit-fields", constexprBitFieldTests),
   ("integer types of widths in the checker", bitsCheckTests), ("bit-field promotion", bitFieldTests),
   ("parameter types", paramTests), ("va_list operands", vaListTests),
   ("__builtin_expect's order on each target", expectOrderTests),
   ("the va_list composite", vaListCompositeTests),
   ("variably modified statics", vmStaticTests), ("file-scope asm", fileAsmTests),
   ("type queries and identity casts", typeQueryTests), ("VLA pointer updates", vmPtrUpdateTests), ("embedder builtins", builtinTests),
   ("cast expressions", castFlagTests), ("--emit=c typeof fallbacks", typeofFallbackTests),
   ("--emit=c FENV_ACCESS in declarators", fenvDeclaratorTests), ("variadic embedder builtins", variadicBuiltinTests),
   ("transparent unions", transparentTests), ("#pragma STDC FENV_ACCESS", fenvTests),
   ("source facts", sourceFactTests), ("declaration points", declPointTests),
   ("declaration listing", declListingTests), ("variably modified fixes", vlaFixTests),
   ("outermost parameter bounds", outerBoundTests), ("generated type names", typeNameTests),
   ("null pointer constants", nullPointerTests), ("character pointer signedness", charSignTests)]

end LeanCFrontendTests.BodyTests
