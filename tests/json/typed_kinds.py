# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0, see the file LICENSE.
"""Every kind of the typed source tree's JSON encoding, made by typing
and round-tripped (#533).

The kinds are read from the encoder, LeanCFrontend/TypedSource/Json.lean
(`codec_kinds`), so that a new kind cannot be missed: each node kind
(`nodeKind`), each kind each encoding function writes (`kindObj`,
`kindOnly`: the kinds of initialisers, statements, atomic operations,
written parts, ...), each constant expression's site (`constSiteKind`),
and, under the constructor that writes them, the kinds of the objects
inside one (a builtin call's lowering, an offsetof designator, a for
statement's first clause, ...), with those whose kind the tree holds as a
string (the wrappers of a callee or of an attribute's name, the written
constructs of a bound's assignment), which the decoder lists. And the
kinds of the AST's encoding functions the typed encoder calls, directly
or through another (LeanCFrontend/Ast/Json.lean: a builtin's, a type's,
an arithmetic or comparison kind's, an array length's, a variable
reference's, an atomic operation's, an `asm` place's, a subobject
step's; `shared_kinds`), found by following the calls, so that a kind of
a part the typed tree shares with the AST is not missed either; but for
the AST's own expressions (the AST value of a scalar initialiser), whose
kinds are the AST's encoding's, which tests/json checks, and the AST's
functions the typed encoder never runs (`AST_UNRUN`, with why).

The inputs (`INPUTS`) are small programs, each with its frontend flags.
For each, `--emit=typed-json-roundtrip` must pass and the `--emit=typed-json`
output must validate against docs/typed-source.schema.json; the
validator (tests/json/schema.py --kinds) records the kinds the documents
have, where the schema has them, and every kind of the encoder must be
among them, at its place (`PLACES`), or the check fails, naming it. The
few kinds typing does not make (`NOT_MADE`, each with why) are made by a
document crafted from an input's instead, which must validate (their round
trip is a unit test: `unmadeKindsRoundTrip`, `embedderRoundTrip`); an
input that makes one fails the check. The inputs
for the second target need its cross compiler ($AARCH64_CC, default
aarch64-linux-gnu-gcc): without it they are skipped, and the kinds only
they make (`SKIPPED_MAKE`) are said to be unchecked (scripts/typed-roundtrip.sh
checks them in the aarch64 container).

Usage: typed_kinds.py LEAN_CFRONT      run the inputs and check
       typed_kinds.py --codec          list the encoder's kinds
       typed_kinds.py --missing KINDS  the encoder's kinds that a kinds file
                                       of schema.py --kinds does not have
                                       (scripts/typed-roundtrip.sh's report of the
                                       kinds a whole corpus makes)
"""
import copy
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CODEC = os.path.join(ROOT, "LeanCFrontend", "TypedSource", "Json.lean")
SCHEMA = os.path.join(ROOT, "docs", "typed-source.schema.json")
VALIDATOR = os.path.join(ROOT, "tests", "json", "schema.py")

# Encoding functions whose own kinds are another function's (the node kinds
# of `wNode` are `nodeKind`'s, the sites of `wConstExpr` `constSiteKind`'s):
# every kind they write is that of an object inside one.
NO_OWN_KINDS = {"wNode", "wConstExpr"}
# The decoder's functions, by the encoder's they invert (for the kinds a
# tree holds as strings).
DECODER_OF = {"decNode": "wNode", "decWrittenPart": "wWrittenPart"}


def codec_kinds(path=CODEC):
    """The encoder's kinds, as a set of (category, kind): the category is
    the encoding function, and, for the kind of an object inside one, the
    constructor whose arm writes it (`wStmt/for`), or `wAtomic/` for the
    function's own helpers before its arms."""
    with open(path, encoding="utf-8") as f:
        text = f.read()
    enc, dec = text.split("/-! ## Decoding -/", 1)
    out = set()
    fn = arm = None
    own_done = False
    for line in enc.splitlines():
        m = re.match(r"^(?:partial )?def (\w+)", line)
        if m:
            fn, arm, own_done = m.group(1), "", False
            continue
        if fn is None:
            continue
        if fn in ("nodeKind", "constSiteKind"):
            for k in re.findall(r'=> "(\w+)"', line):
                out.add((fn, k))
            continue
        m = re.match(r"^  \| \.(\w+)", line)
        if m:
            arm, own_done = m.group(1), fn in NO_OWN_KINDS
        for m in re.finditer(r"kind(?:Obj|Only) ", line):
            # A literal, a kind function's, or a kind held as a string
            # (below): any other form would hide its kinds.
            rest = line[m.end():]
            if not re.match(r'"\w+"|\((?:nodeKind|constSiteKind) |[a-z]\w*(;|$)', rest):
                raise SystemExit(f"FAIL typed_kinds.py: {fn} writes a kind as {rest.strip()}, "
                                 "which codec_kinds does not read")
        for k in re.findall(r'kind(?:Obj|Only) "(\w+)"', line):
            if arm and not own_done:
                out.add((fn, k))
                own_done = True
            else:
                out.add((f"{fn}/{arm}", k))
        if re.search(r"kindObj [a-z]\w*\b", line):
            # A kind held as a string: the decoder lists them (below).
            out.add((f"{fn}/{arm}", None))
    # The kinds held as strings, as the decoder accepts them: in the arm of
    # the same kind of the function that inverts the encoder's, its check
    # `unless k == "a" || k == "b" ...`.
    fn = arm = None
    held = {}
    for line in dec.splitlines():
        m = re.match(r"^(?:partial )?def (\w+)", line)
        if m:
            fn, arm = DECODER_OF.get(m.group(1)), None
            continue
        m = re.match(r'^  \| "(\w+)" =>', line)
        if m:
            arm = m.group(1)
        if fn and arm and "unless k ==" in line:
            held.setdefault(f"{fn}/{arm}", set()).update(re.findall(r'k == "(\w+)"', line))
    for cat in sorted({c for c, k in out if k is None}):
        out.discard((cat, None))
        if cat not in held:
            raise SystemExit(f"FAIL typed_kinds.py: the kinds {cat} writes are held as strings, "
                             "and the decoder does not list them")
        out |= {(cat, k) for k in held[cat]}
    out |= shared_kinds(enc)
    for cat in PLACES:
        if not any(c == cat for c, _ in out):
            raise SystemExit(f"FAIL typed_kinds.py: the encoder has no kinds of {cat}: "
                             "has codec_kinds lost track of them?")
    return out


# The AST's encoding functions the typed encoder shares
# (LeanCFrontend/Ast/Json.lean, `Ast.JsonCodec`): each one that writes a
# kind, and that the typed encoder calls, directly or through another, is
# the category `Ast.<name>` (a builtin's kind `Ast.wBuiltin`, a type's
# `Ast.internIdx`, ...). The AST's own expression and statement encoders,
# which the typed encoder calls only for the AST value of a scalar
# initialiser (`astExpr`), are not followed: their kinds are the AST's,
# whose encoding tests/json checks (`AST_OWN`).
AST_CODEC = os.path.join(ROOT, "LeanCFrontend", "Ast", "Json.lean")
AST_OWN = {"wExpr", "wNode", "wInitStep", "wStmt", "nodeKind"}
# The AST's functions the typed encoder reaches but never runs, and why.
AST_UNRUN = {
    "wGlobalInit": "an object of the typed tree has a null init (its initialiser is in "
                   "globalInits, and the decoder refuses another)",
}
# The AST's functions that write the kind their caller names (`wWidthKind
# "ctz" w`): the kinds are the caller's.
AST_KIND_FNS = {"wWidthKind"}


def ast_defs(path=AST_CODEC):
    """The AST encoder's definitions, by name: their text."""
    with open(path, encoding="utf-8") as f:
        text = f.read()
    m = re.search(r"^/-! ## Encoding", text, re.M)
    enc = text[m.start():text.index("/-! ## Decoding -/")]
    defs, name = {}, None
    for line in enc.splitlines():
        m = re.match(r"^(?:@\[[^\]]*\] )?(?:private )?(?:partial )?def (\w+)", line)
        if m:
            name = m.group(1)
            defs[name] = []
        elif re.match(r"^\S", line) and not line.startswith(("--", "/-", "end", "mutual")):
            name = None
        if name:
            defs[name].append(line)
    return {k: "\n".join(v) for k, v in defs.items()}


def shared_kinds(typed_enc):
    """The kinds of the AST's encoding functions the typed encoder
    `typed_enc` reaches (`Ast.<name>`, kind)."""
    defs = ast_defs()
    ident = re.compile(r"(?<![\w.])(?:Ast\.JsonCodec\.)?(\w+)")
    def refs(text):
        return {m.group(1) for m in ident.finditer(text)} & defs.keys()
    # (The typed encoder's own definitions hide the AST's of the same name.)
    own = set(re.findall(r"^(?:partial )?def (\w+)", typed_enc, re.M))
    todo = [d for d in refs(typed_enc) if d not in own or f"Ast.JsonCodec.{d}" in typed_enc]
    seen = set()
    out = set()
    while todo:
        d = todo.pop()
        if d in seen or d in AST_OWN or d in AST_UNRUN or d in AST_KIND_FNS:
            continue
        seen.add(d)
        body = defs[d]
        for m in re.finditer(r"kind(?:Obj|Only) ", body):
            rest = body[m.end():]
            if not re.match(r'"\w+"', rest) and d not in ("kindObj", "kindOnly"):
                raise SystemExit(f"FAIL typed_kinds.py: Ast.{d} writes a kind as "
                                 f"{rest.splitlines()[0].strip()}, which codec_kinds does not read")
        ks = set(re.findall(r'(?:kind(?:Obj|Only)|' + "|".join(AST_KIND_FNS) + r') "(\w+)"', body))
        if ks:
            out |= {(f"Ast.{d}", k) for k in ks}
        todo.extend(refs(body) - {d})
    for d in AST_UNRUN:
        if d not in defs:
            raise SystemExit(f"FAIL typed_kinds.py: AST_UNRUN lists Ast.{d}, which the AST encoder does not have")
    for c, _ in out:
        if c not in PLACES:
            raise SystemExit(f"FAIL typed_kinds.py: the typed encoder reaches {c}, which writes kinds, "
                             "with no place in the schema (add it to PLACES)")
    return out


# Where the schema has each category's kinds (schema.py --kinds places).
# The expressions and atomic operations of an atomic compound assignment's
# lowering are those of the scoped copies of `expr`, `atomic` and
# `stmtExprValue` (`exprL`, `exprLR`, ..., tests/json/typed_schema.py,
# #660), whose kinds are at those places too (added below).
PLACES = {
    "Ast.internPointer": ["type"],
    "Ast.internArray": ["type"],
    "Ast.internIdx": ["type"],
    "Ast.wArrayLen": ["arrayLen"],
    "Ast.wArithKind": ["arithKind"],
    "Ast.wCmpKind": ["cmpKind"],
    "Ast.wVarRef": ["varRef"],
    "Ast.wStep": ["step"],
    "Ast.wBuiltin": ["builtin"],
    "Ast.wRMWOp": ["rmwOp"],
    "Ast.wAsmPlace": ["asmPlace"],
    "nodeKind": ["expr", "stmtExprValue"],
    # (An operand of an atomic compound assignment named in its lowering,
    # #660: an expression there only.)
    "wExpr/": ["exprL", "exprLR"],
    "wNode/offsetof": ["expr/designators"],
    "wNode/builtinCall": ["expr/lowering"],
    "wNode/calleeWrappers": ["expr/wrappers"],
    "wPtrConst": ["ptrConst"],
    "wAtomic": ["atomic"],
    "wAtomic/": ["atomic/order", "atomic/success", "atomic/failure"],
    "wInit": ["init"],
    "wInit/list": ["init/items/designators"],
    "wInitStep": ["initStep"],
    "wStmt": ["stmt"],
    "wStmt/for": ["forInit"],
    "constSiteKind": ["constExpr"],
    "wWrittenPart": ["writtenPart"],
    "wWrittenPart/attrName": ["writtenPart/wrappers"],
    "wWrittenPart/boundAssign": ["writtenPart/written"],
}
SCOPED = ("expr", "atomic", "stmtExprValue")
for _cat, _places in PLACES.items():
    if _cat != "wExpr/":
        PLACES[_cat] = _places + [f"{p.split('/', 1)[0]}{x}" + (f"/{p.split('/', 1)[1]}" if "/" in p else "")
                                  for x in ("L", "LR") for p in _places if p.split("/", 1)[0] in SCOPED]


def missing(kinds, seen):
    """The kinds of `kinds` that `seen` (a set of (place, kind)) does not
    have at their places; a category without places fails."""
    out = []
    for cat, k in sorted(kinds):
        if cat not in PLACES:
            raise SystemExit(f"FAIL typed_kinds.py: no place in the schema for the kinds of {cat} "
                             "(add it to PLACES)")
        if not any((p, k) in seen for p in PLACES[cat]):
            out.append((cat, k))
    return out


def read_seen(path):
    seen, where = set(), {}
    with open(path, encoding="utf-8") as f:
        for line in f:
            place, k, src = line.rstrip("\n").split(" ", 2)
            seen.add((place, k))
            where.setdefault((place, k), src)
    return seen, where


# The inputs: (name, flags, source). Each is small; together they make
# every kind of the encoder (`run` fails, naming the kind, otherwise).
INPUTS = [
    ("expressions", ["-std=gnu17"], """\
struct S { int a; unsigned b : 3; } s;
enum E { A = 1, B };
int g(int, ...);
int f(int x, int *p, double d) {
  int y = (x + 1) * 2;
  y = -x; y = !x; y = ~x;
  y = (x < 2 && x > 0) || x == 3;
  y = x ? 1 : 2;
  y = (x, 3);
  y += 2; y++; ++y;
  p += 1; p++; y = p - p;
  y = *p + p[1];
  int *q = &y;
  y = s.a + s.b + A;
  d = 1.5;
  y = sizeof x + sizeof (int) + _Alignof (int) + __alignof__ (x);
  const char *str = "hi";
  y = g(1, 2) + __extension__ 1 + +x + (int) d + *q + str[0];
  return y;
}
"""),
    ("complex", ["-std=gnu17"], """\
double f(double x) {
  _Complex double z = 1.0 + 2.0i;
  double r = __real__ z + __imag__ z + __real__ x + __imag__ x;
  return r + (z == 2.0i);
}
"""),
    ("builtins", ["-std=gnu17"], """\
void *alloca(unsigned long);
struct T { int a; struct { int b; } m[2]; };
long f(int x, char *buf, double d, unsigned long n) {
  long y = __builtin_offsetof(struct T, m[1].b);
  y += __builtin_types_compatible_p(int, long);
  y += __builtin_constant_p(x) + __builtin_expect(x, 1) + __builtin_expect(x + 0.5, 1)
    + __builtin_expect(x++, y++);
  y += _Generic(x, int: 1, default: 2);
  char *a1 = (__builtin_alloca)(n), *a2 = (*alloca)(n), *a3 = (&alloca)(n);
  y += __builtin_strlen("abc") + (long) __builtin_fabs(d) + (long) __builtin_inf();
  __builtin_strcpy(buf, "x");
  y += (long) __builtin_huge_val() + __builtin_popcount(x);
  return y + (long) __builtin_sqrt(d) + (long) __builtin_nan("") + a1[0] + a2[0] + a3[0];
}
"""),
    ("folds", ["-std=gnu17"], """\
#define C(x, y) __builtin_complex((double)(x), (double)(y))
#define BIG C(1e308, 1e308)
double _Complex g(void) { return C(__real__(BIG * BIG), 0.0) + (BIG * BIG) * C(1.0, 0.0); }
int lf(int *p, int x) { return __atomic_is_lock_free(sizeof (int), (x++, p)) + __atomic_always_lock_free(4, 0); }
int k(int x) { static int s = 1 ? 2 : 3; return s + (1 ? x : 0); }
"""),
    ("statements", ["-std=gnu17"], """\
int g(int);
int f(int n) {
  int r = 0;
  for (int i = 0; i < n; i++) { if (i == 2) continue; r += i; }
  for (r = 0; r < n; r++) ;
  for (;;) break;
  while (n > 0) n--;
  do { n++; } while (n < 3);
  switch (n) { case 1: r = 1; break; case 2 ... 4: r = 2; default: r = 3; }
  if (n) r++; else ;
  if (r)
#pragma GCC diagnostic push
    r--;
  goto out;
out:
  {
    void *l = &&next;
    goto *l;
  }
next:
  __asm__ volatile ("" : "=r"(r) : "r"(n));
  typedef int T;
  T t = r;
  static int z;
#pragma GCC diagnostic push
  r = t + z;
  return g(r);
}
void v(void) { return; }
"""),
    ("initialisers", ["-std=gnu23"], """\
typedef struct { int x; } T;
struct P { int a, b; char s[4]; int arr[4]; };
int g(void);
T gt = (T){};
static void *lab;
int *pi = (int *) 4;
int *gc = (int[]){ 1, 2 };
int gv;
int *pa = &gv;
struct P gp = { .a = 1, .s = "ab", .arr = { [0 ... 2] = 5, [3] = 6 } };
int f(int n) {
  static int none;
  T t = (T){};
  T t2 = (T){ .x = 1 };
  int i = (int){};
  struct P p = { .b = n, .s = "x", .arr = { [0 ... 3] = g() } };
  int a[3] = {};
  struct { T a; int b[2]; } q = { .a = (T){}, .b = {} };
  T w[2] = { (T){}, [1] = (T){} };
  int *c = (int[]){ 1, 2 };
  static void *ll = &&done;
  lab = ll;
done:
  return none + t.x + t2.x + i + p.b + a[0] + q.b[0] + w[0].x + c[0] + (T){}.x;
}
"""),
    ("vla", ["-std=gnu17"], """\
int f(int n, int m, int (*p)[n]) {
  int a[n][m];
  typedef int A[n++];
  A b;
  int (*q)[m] = a;
  q = q + 1; q++; q += 2; q -= 1; --q;
  long d = q - a;
  long s = sizeof a + sizeof (int[n]) + sizeof *p + sizeof b + sizeof (int (*)[n]);
  int (*r)[n] = (int (*)[n]) p;
  static int (*sp)[4];
  __typeof__ (int [n]) *tp = 0;
  __typeof__ (q++) tq = q;
  return (int) (s + d) + (r != 0) + (sp != 0) + (tp != 0);
}
int h(int n) { static int (*vs)[n]; return vs != 0; }
"""),
    ("stmt-exprs", ["-std=gnu17"], """\
int f(int n) {
  int v = ({ int c[n]; c[0] = 1; c[0]; });
  int w = ({ int t = n; t; });
  return v + w + ({ n + 1; });
}
"""),
    ("varargs", ["-std=gnu17"], """\
int f(int n, ...) {
  __builtin_va_list ap, aq;
  __builtin_va_start(ap, n);
  __builtin_va_copy(aq, ap);
  int x = __builtin_va_arg(ap, int);
  __builtin_va_end(ap);
  __builtin_va_end(aq);
  return x;
}
"""),
    ("va-list-copy", ["-std=gnu17", "--target=aarch64-linux"], """\
__builtin_va_list get(void);
void g(__builtin_va_list d) { __builtin_va_copy(d, get()); }
"""),
    ("expect-value-first", ["-std=gnu17", "--target=aarch64-linux"], """\
long k, g;
long f(int x) { return __builtin_expect(g, k++) + __builtin_expect(x, k++); }
"""),
    ("atomics", ["-std=gnu17"], """\
__extension__ typedef unsigned __int128 u128;
_Atomic u128 x;
_Atomic int ai;
struct __attribute__((packed)) p { char c; int i; int *q; } s;
int order(void);
u128 ga;
int z1 = sizeof __atomic_compare_exchange(&x, &ga, &ga, order(), 5, 5);
u128 f(u128 v, struct p *ps, int *ip) {
  x++;
  x *= v;
  ai += 2;
  u128 rd = x;
  x = rd;
  __atomic_load(&x, &rd, __ATOMIC_SEQ_CST);
  ai = 3;
  int k = ai;
  u128 a = __atomic_fetch_add(&x, v, __ATOMIC_ACQ_REL);
  a += __atomic_load_n(&x, __ATOMIC_SEQ_CST);
  __atomic_store_n(&x, a, __ATOMIC_SEQ_CST);
  a += __atomic_exchange_n(&x, a, __ATOMIC_SEQ_CST);
  a += __sync_fetch_and_sub(&x, 3);
  a += __sync_val_compare_and_swap(&x, a, 0);
  a += __sync_bool_compare_and_swap(&x, a, 0);
  a += __sync_val_compare_and_swap(ip, 1, 2);
  __atomic_fetch_or(&ps->i, 4, __ATOMIC_SEQ_CST);
  __atomic_add_fetch(&s.q, sizeof(int), order());
  __atomic_thread_fence(order());
  __atomic_signal_fence(__ATOMIC_SEQ_CST);
  __atomic_thread_fence(__ATOMIC_SEQ_CST);
  int e = 0;
  __atomic_compare_exchange_n(&ps->i, &e, 1, order(), __ATOMIC_SEQ_CST, __ATOMIC_RELAXED);
  __atomic_compare_exchange_n(ip, &e, 1, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED);
  __atomic_compare_exchange_n(&x, &a, 1, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED);
  __atomic_store_n(ip, 1, __ATOMIC_RELAXED);
  e += __atomic_load_n(ip, __ATOMIC_RELAXED) + __atomic_exchange_n(ip, 2, __ATOMIC_RELAXED);
  e += __atomic_fetch_add(ip, 1, __ATOMIC_RELAXED);
  return a + k + e + __atomic_test_and_set(&s.c, order());
}
"""),
    ("constants", ["-std=gnu23"], """\
enum E { A = 1 + 1, B };
struct S { int b : 1 + 2; int : 0; _Alignas(8) int c; _Alignas(long) int d; } s;
int arr[2 + 1] __attribute__((aligned(4 * 2)));
_Static_assert(1 + 1 == 2, "two");
int f(int x) {
  switch (x) { case 1 + 0: return 1; case 2 ... 3 + 1: return 2; }
  return 0;
}
"""),
    ("written", ["-std=gnu23"], """\
void dealloc(void *);
void *m1(int) __attribute__((malloc((dealloc))));
void *m2(int) __attribute__((malloc(&dealloc)));
void *m3(int) __attribute__((malloc(*dealloc)));
int __attribute__((mode(QI))) q;
_Atomic(int) at;
int (x);
int *ptr;
typeof (int) ti;
typeof_unqual (const int) tu;
int sect __attribute__((section("data2")));
int ra asm ("rb");
void p(int n, int a[n]);
void st(int n, int a[*]);
void vp(void);
void *al(int) __attribute__((alloc_size(1)));
typedef int TD;
TD *tdp;
void dt(int (*)(TD));
int alg __attribute__((aligned(16)));
int f(int n, int a[static 4]) {
  int (*v)[n] = 0;
  return (int) sizeof (int (*)[n]) + (v != 0) + a[0];
}
"""),
    ("bound-assign", ["-std=gnu17"], """\
typedef unsigned long size_t;
int f(int n) {
  size_t __vla_bound_1;
  int x = ((__vla_bound_1 = n), 0);
  (__vla_bound_1) = n;
  return x;
}
"""),
    ("int-ptr-add", ["-std=gnu17", "-fpermissive"], """\
int f(int i, char *p) { i += p; return i; }
int h(char *p) { _Atomic int a = 0; a += p; return a; }
"""),
    # The kinds of the AST's parts (Ast.<name>) the others do not make.
    ("shared", ["-std=gnu17"], """\
typedef __builtin_va_list va_list;
int g(int, ...);
extern inline __attribute__((always_inline, gnu_inline)) int fw(int a, ...) {
  return g(a, __builtin_va_arg_pack()) + __builtin_va_arg_pack_len();
}
int f(int x, unsigned u, float fl, double d, long double ld, _Complex float cf, char *p) {
  int r = 0;
  fl = fl + fl; ld = ld * ld; cf = cf + cf;
  r += fl < fl; r += d < d; r += ld < ld; r += cf == cf;
  int m; __asm__ ("" : "=r" (r), "=m" (m) : "i" (1), "n" (2), "0" (x));
  r += __builtin_bswap32(u) + __builtin_clz(u) + __builtin_ctz(u);
  d = __builtin_copysign(d, 1.0) + __builtin_floor(d);
  __builtin_memcpy(&r, &x, sizeof r);
  r += __builtin_object_size(p, 0) + __builtin_dynamic_object_size(p, 0);
  int o;
  r += __builtin_add_overflow(x, 1, &o) + __builtin_add_overflow_p(x, 1, (int) 0);
  if (x == 7) __builtin_trap();
  if (x == 8) __builtin_unreachable();
  _Atomic int ai = 0;
  r += __atomic_nand_fetch(&r, 1, 5);
  return r + fw(1, 2);
}
"""),
    ("c23", ["-std=gnu23"], """\
enum E : long { A } e;
typeof (nullptr) np = nullptr;
"""),
    ("elementwise", ["-std=gnu17", "--elementwise-builtins"], """\
double f(double a, double b) { return __builtin_elementwise_maximum(a, b); }
"""),
    ("vla-compound", ["-std=gnu17"], """\
int f(int n, int (*a)[n]) {
  int (*p)[n] = (int (*)[n++]){ a };
  long lx = n, k = 0;
  lx = __builtin_expect(lx, 1L) + __builtin_expect(lx, k++);
  return p != 0;
}
"""),
]

# The kinds an input for the second target alone makes, which a host
# without its cross compiler ($AARCH64_CC) cannot check: a va_list
# rvalue, a structure there; __builtin_expect's value held in a
# temporary before a hint with side effects, as GCC for AArch64 evaluates
# it (#538).
SKIPPED_MAKE = {"va-list-copy": {("nodeKind", "vaListCopy")},
                "expect-value-first": {("wNode/builtinCall", "valueFirstArg"),
                                       ("wNode/builtinCall", "valueFirstConv")}}


# The kinds of the encoder that typing does not make, and why: each is
# made by a document crafted from one an input makes (`craft`), which must
# validate, and round-trips in the unit tests (`unmadeKindsRoundTrip`,
# tests/LeanCFrontendTests/TypedSource.lean). An input that makes one
# fails the check, so that the list stays true.
NOT_MADE = {
    ("wInit", "steps"): "only a compound literal of an AST expression read back (Expr.ofAst) has it",
    ("wInitStep", "store"): "only in Init.steps",
    ("wInitStep", "zero"): "only in Init.steps",
    ("wInitStep", "string"): "only in Init.steps",
    ("Ast.wStep", "member"): "only in the paths of Init.steps",
    ("Ast.wStep", "element"): "only in the paths of Init.steps",
    ("Ast.wBuiltin", "embedder"): "only a call of an embedder's builtin (Env.builtins, of the API: "
                                  "the command line declares none)",
    ("wStmt", "vlaAlloc"): "only in a block read back from the AST (Stmt.ofAst); typing gives vlaObject",
}


def first(v, pred):
    """The first part of the JSON value `v` (depth first) that is `pred`'s."""
    if pred(v):
        return v
    for x in (v.values() if isinstance(v, dict) else v if isinstance(v, list) else []):
        r = first(x, pred)
        if r is not None:
            return r
    return None


def first_node(doc, kind):
    """The first expression node of `doc` of the kind `kind`."""
    return first(doc, lambda v: isinstance(v, dict) and v.get("kind") == kind and "span" in v)


def craft(doc, builtin):
    """`doc` (a typed source tree with an object with an initialiser and a
    function with a body) with the kinds of NOT_MADE: the first object's
    initialiser steps already made, and a vlaAlloc first in the body,
    whose size is the node `builtin` (a builtin call) made an embedder's."""
    e = first_node(doc, "intConst")
    inits = doc.get("globalInits", [])
    k = next(i for i, x in enumerate(inits) if x is not None)
    inits[k]["init"] = {"kind": "steps", "steps": [
        {"kind": "store", "path": [{"kind": "member", "composite": 0, "index": 0},
                                   {"kind": "element", "index": 0}], "value": e},
        {"kind": "zero", "path": [{"kind": "element", "index": 1}]},
        {"kind": "string", "path": [], "units": [97, 0], "count": 2}]}
    f = next(f for f in doc["functions"] if f["body"] is not None)
    # (Its size an embedder's builtin call: a builtin call of `builtin`'s.)
    call = copy.deepcopy(builtin)
    call["b"] = {"kind": "embedder"}
    f["body"]["body"]["body"].insert(0, {"kind": "vlaAlloc", "name": "v", "size": call, "align": 4})
    return doc


def run(bin_):
    kinds = codec_kinds()
    for ck in NOT_MADE:
        if ck not in kinds:
            raise SystemExit(f"FAIL typed_kinds.py: NOT_MADE lists {ck}, which the encoder does not write")
    cross = os.environ.get("AARCH64_CC", "aarch64-linux-gnu-gcc")
    have_cross = shutil.which(cross) is not None
    bad = 0
    skipped = []
    with tempfile.TemporaryDirectory() as d:
        # (The frontend's own headers in a directory of the check's, as
        # tests/staged/run.sh has them: $HOME may not be writable.)
        env = dict(os.environ, XDG_CACHE_HOME=os.path.join(d, "cache"))
        docs = []
        for name, flags, src in INPUTS:
            if "--target=aarch64-linux" in flags:
                if not have_cross:
                    skipped.append(name)
                    continue
                flags = flags + [f"--cc={cross}"]
            c = os.path.join(d, name + ".c")
            with open(c, "w", encoding="utf-8") as f:
                f.write(src)
            r = subprocess.run([bin_, *flags, "-w", "--emit=typed-json-roundtrip", c],
                               capture_output=True, text=True, env=env)
            if r.returncode != 0:
                print(f"FAIL {name}: --emit=typed-json-roundtrip: {(r.stderr or r.stdout).strip()[:400]}")
                bad += 1
                continue
            j = os.path.join(d, name + ".json")
            r = subprocess.run([bin_, *flags, "-w", "--emit=typed-json", "-o", j, c],
                               capture_output=True, text=True, env=env)
            if r.returncode != 0:
                print(f"FAIL {name}: --emit=typed-json: {r.stderr.strip()[:400]}")
                bad += 1
                continue
            docs.append(j)
        out = os.path.join(d, "kinds.txt")
        crafted = os.path.join(d, "crafted.json")
        # (From the initialisers', which has both, and a builtin call of the
        # builtins'.)
        for name in ("initialisers", "builtins"):
            if os.path.join(d, name + ".json") not in docs:
                print(f"FAIL the crafted document is made from the input {name}'s, which failed")
                return 1
        with open(os.path.join(d, "builtins.json"), encoding="utf-8") as f:
            builtin = first_node(json.load(f), "builtin")
        with open(os.path.join(d, "initialisers.json"), encoding="utf-8") as f:
            doc = craft(json.load(f), builtin)
        with open(crafted, "w", encoding="utf-8") as f:
            json.dump(doc, f)
        r = subprocess.run([sys.executable, "-I", VALIDATOR, "--kinds", out, SCHEMA, *docs, crafted],
                           capture_output=True, text=True)
        if r.returncode != 0:
            print(r.stdout.strip())
            bad += 1
        seen, made = set(), set()
        if os.path.exists(out):
            with open(out, encoding="utf-8") as f:
                for line in f:
                    place, k, src = line.rstrip("\n").split(" ", 2)
                    seen.add((place, k))
                    if src != crafted:
                        made.add((place, k))
        unmade = {ck for ck in kinds if ck not in NOT_MADE}
        gaps = missing(unmade, made)
        # (The kinds only the inputs skipped here make are checked where
        # they run.)
        skipped_kinds = set()
        for name in skipped:
            skipped_kinds |= SKIPPED_MAKE.get(name, set())
        for cat, k in gaps:
            if (cat, k) in skipped_kinds:
                continue
            print(f"FAIL no input makes the kind {k} ({cat}, at {' or '.join(PLACES[cat])})")
            bad += 1
        for ck in sorted(NOT_MADE):
            if not missing({ck}, made):
                print(f"FAIL an input makes {ck[1]} ({ck[0]}), which NOT_MADE says typing does not make")
                bad += 1
            elif missing({ck}, seen):
                print(f"FAIL the crafted document does not have {ck[1]} ({ck[0]})")
                bad += 1
        for name in skipped:
            print(f"skipped {name} (no {cross}): it makes "
                  + ", ".join(sorted(k for _, k in SKIPPED_MAKE.get(name, set()))))
        later = [g for g in gaps if g in skipped_kinds]
        print(f"typed kinds: {len(INPUTS) - len(skipped)} inputs, {len(kinds)} kinds of the encoder: "
              f"{len(unmade) - len(gaps)} made by typing, round-tripped and validated, "
              f"{len(NOT_MADE)} by a crafted document only, {len(later)} by the inputs skipped here only, "
              f"{len(gaps) - len(later)} by none")
        return 1 if bad else 0


def main():
    a = sys.argv[1:]
    if a == ["--codec"]:
        for cat, k in sorted(codec_kinds()):
            print(cat, k)
        return 0
    if len(a) == 2 and a[0] == "--missing":
        seen, _ = read_seen(a[1])
        gaps = missing(codec_kinds(), seen)
        for cat, k in gaps:
            print(f"not made: {k} ({cat})")
        return 0
    if len(a) == 1:
        return run(a[0])
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main())
