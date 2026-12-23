#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0, see the file LICENSE.
#
# GCC's may_alias through --emit=c (#480; docs/AST.md, *May-alias types*),
# against GCC's own alias analysis. Each case is a function
#
#   long f(long *a, PT b) { *a = 1; ACCESS; return *a; }
#
# called with `b` pointing to the `long` it writes through `a`, after the
# declarations DECLS. At -O2, GCC returns 1 when it takes the access
# through `b` not to alias `*a` (C11 6.5p7), and the value ACCESS stored
# when the access is `may_alias`. For each case, the original and its
# `--emit=c` output, compiled by $GCC at -O2, must return the same: the
# output keeps the attribute exactly where GCC honours it in the original
# (that the case is not refused, and that the output is a fixed point of
# --emit=c, are checked too). The cases where GCC returns 1 show that the
# attribute is not added where it was not.
#
# Then the placements GCC ignores silently, and the frontend with a
# warning: `attr.ignored` (#480 review: "don't drop silently"), but before
# the tag of a specifier without a body, where the frontend is silent as
# GCC is (#549).
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
GCC="${GCC:-gcc}"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
fail=0; pass=0
bad() { echo "FAIL $*"; fail=1; }

n=0; seen=
while IFS='|' read -r decls pt acc; do
  [ -z "$pt" ] && continue
  n=$((n + 1))
  f="$work/c$n.c"
  printf '#include <stdio.h>\n%s\n__attribute__((noinline)) long f(long *a, %s b) { *a = 1; %s; return *a; }\nint main(void) { long x; printf("%%ld\\n", f(&x, (%s)&x)); return 0; }\n' \
    "$decls" "$pt" "$acc" "$pt" > "$f"
  if ! "$GCC" -std=gnu17 -O2 -w -o "$work/g$n" "$f" 2> "$work/err"; then bad "case $n: $GCC rejects it: $decls"; continue; fi
  g=$("$work/g$n")
  if ! "$BIN" --cc="$GCC" --emit=c "$f" > "$work/e$n.c" 2> "$work/err"; then
    bad "case $n: refused: $decls | $pt | $acc"; sed 's/^/  /' "$work/err"; continue
  fi
  if ! "$GCC" -std=gnu17 -O2 -w -o "$work/h$n" "$work/e$n.c" 2> "$work/err"; then
    bad "case $n: the output does not compile: $decls"; continue
  fi
  e=$("$work/h$n")
  "$BIN" --cc="$GCC" --emit=c "$work/e$n.c" > "$work/e2_$n.c" 2> /dev/null
  if [ "$g" != "$e" ]; then bad "case $n: GCC returns $g for the original, $e for the output: $decls | $pt | $acc"
  elif ! cmp -s "$work/e$n.c" "$work/e2_$n.c"; then bad "case $n: --emit=c is not a fixed point: $decls"
  else pass=$((pass + 1)); seen="$seen $g"; fi
done <<'EOF'
|double *|*b = 0
typedef double D __attribute__((may_alias));|D *|*b = 0
typedef double __attribute__((may_alias)) D;|D *|*b = 0
typedef __attribute__((may_alias)) double D;|D *|*b = 0
typedef double D; typedef D E __attribute__((may_alias));|E *|*b = 0
typedef double D __attribute__((may_alias)); typedef D E;|E *|*b = 0
typedef double D __attribute__((may_alias));|const volatile D *|*(double *)b = 0
typedef double D __attribute__((may_alias));|volatile D *|*b = 0
typedef double D __attribute__((may_alias));|__typeof__(D) *|*b = 0
typedef double D __attribute__((may_alias)); D dd;|__typeof__(dd) *|*b = 0
typedef double D __attribute__((may_alias));|void *|*(D *)b = 0
struct __attribute__((may_alias)) S { double a; };|struct S *|b->a = 0
struct S { double a; } __attribute__((may_alias));|struct S *|b->a = 0
struct S { double a; };|struct S *|b->a = 0
struct __attribute__((may_alias)) S { double a; };|struct S *|*b = (struct S){0}
union __attribute__((may_alias)) U { double a; };|union U *|b->a = 0
struct S2 *gp; struct S2 { double a; } __attribute__((may_alias));|__typeof__(gp)|b->a = 0
typedef double *DP __attribute__((may_alias));|DP *|*b = 0
typedef double *DP;|DP *|*b = 0
typedef double D __attribute__((may_alias)); typedef D *DP;|DP|*b = 0
double v2 __attribute__((may_alias));|__typeof__(v2) *|*b = 0
__attribute__((may_alias)) double v2;|__typeof__(v2) *|*b = 0
double * __attribute__((may_alias)) v2;|__typeof__(v2)|*b = 0
|double * __attribute__((may_alias)) *|*b = 0
|double __attribute__((may_alias)) *|*b = 0
typedef double __attribute__((may_alias)) *DP;|DP *|*b = 0
typedef double __attribute__((may_alias)) *DP;|DP|*b = 0
typedef double *DP __attribute__((may_alias)), DQ;|DQ *|*b = 0
typedef double __attribute__((may_alias)) *DP, DQ;|DQ *|*b = 0
typedef double DQ, __attribute__((may_alias)) DR;|DR *|*b = 0
typedef double D __attribute__((may_alias)); struct S { D a; } ss;|__typeof__(ss.a) *|*b = 0
struct S { double m __attribute__((may_alias)); } ss;|__typeof__(ss.m) *|*b = 0
double (__attribute__((may_alias)) *v);|__typeof__(v) *|*b = 0
double (__attribute__((may_alias)) *v);|__typeof__(v)|*b = 0
typedef double D __attribute__((may_alias)); extern D x1; extern double x1;|__typeof__(x1) *|*b = 0
typedef double D __attribute__((may_alias)); extern D *p1; extern double *p1;|__typeof__(p1)|*b = 0
typedef double D __attribute__((may_alias));|__typeof__(*(1 ? (D *)0 : (double *)0)) *|*b = 0
typedef double D __attribute__((may_alias));|__typeof__(*(1 ? (double *)0 : (D *)0)) *|*b = 0
typedef double D __attribute__((may_alias)); D *gp1; double *gq1; int c;|__typeof__(c ? gp1 : gq1)|*b = 0
typedef double D __attribute__((may_alias));|_Atomic D *|*b = 0
typedef double D __attribute__((may_alias));|_Atomic(D) *|*b = 0
typedef _Atomic double AD __attribute__((may_alias));|AD *|*b = 0
typedef double D; typedef double D __attribute__((may_alias));|D *|*b = 0
typedef double D __attribute__((may_alias)); typedef double D;|D *|*b = 0
typedef double D __attribute__((may_alias)); typedef D A[2]; A aa;|__typeof__(aa[0]) *|*b = 0
typedef double D __attribute__((may_alias)); double gd;|__typeof__(gd + 1.0) *|*b = 0
typedef double D __attribute__((may_alias)); D d; double x; int c;|__typeof__((D)1) *|*b = 0
typedef double D __attribute__((may_alias)); D d; double x; int c;|__typeof__(-d) *|*b = 0
typedef double D __attribute__((may_alias)); D d; double x; int c;|__typeof__((0, d)) *|*b = 0
typedef double D __attribute__((may_alias)); D d; double x; int c;|__typeof__(d = 1) *|*b = 0
typedef double D __attribute__((may_alias)); D d; double x; int c;|__typeof__(d++) *|*b = 0
typedef double D __attribute__((may_alias)); D d; double x; int c;|__typeof__(c ? d : d) *|*b = 0
typedef double D __attribute__((may_alias)); D d; double x; int c;|__typeof__(c ? d : x) *|*b = 0
typedef double D __attribute__((may_alias)); D d; double x; int c;|__typeof__((double)d) *|*b = 0
typedef double D __attribute__((may_alias)); D d; double x; int c;|__typeof__(&d)|*b = 0
typedef double D __attribute__((may_alias)); D d; double x; int c;|__typeof__(!d) *|*(int *)b = 0
typedef long L __attribute__((may_alias)); L l;|__typeof__(~l) *|*b = 0
typedef short S __attribute__((may_alias)); S s;|__typeof__(s++) *|*b = 0
typedef double D __attribute__((may_alias)); D g(void); int h(void);|__typeof__(h()) *|*(long *)b = 0
enum E { Z }; typedef enum E TE __attribute__((may_alias));|TE *|*b = Z
struct S { double a; }; typedef struct S T __attribute__((may_alias));|T *|b->a = 0
struct __attribute__((may_alias)) S2 *ps2; struct S2 { double a; };|struct S2 *|b->a = 0
struct S { double a; }; struct __attribute__((may_alias)) S *q;|struct S *|b->a = 0
struct S { double a; }; struct __attribute__((may_alias)) S *q;|__typeof__(q)|b->a = 0
typedef long long V64 __attribute__((__may_alias__));|V64 *|*b = 0
typedef int V32 __attribute__((__may_alias__));|V32 *|*(long *)b = 0
EOF

# On a parameter, `may_alias` applies after the adjustment (#480 review):
# to the pointer an array or function parameter becomes, whose type
# `__typeof__` gives the next parameter.
for pd in 'double b[2] __attribute__((may_alias))' 'double __attribute__((may_alias)) b[2]' \
          'double b(void) __attribute__((may_alias))' 'double b[2]' 'double *b __attribute__((may_alias))'; do
  n=$((n + 1))
  f="$work/c$n.c"
  printf '#include <stdio.h>\n__attribute__((noinline)) long f(long *a, %s, __typeof__(b) *q) { *a = 1; *q = 0; return *a; }\nint main(void) { long x; printf("%%ld\\n", f(&x, 0, (void *)&x)); return 0; }\n' "$pd" > "$f"
  "$GCC" -std=gnu17 -O2 -w -o "$work/g$n" "$f" || { bad "parameter $pd: $GCC rejects it"; continue; }
  g=$("$work/g$n")
  if ! "$BIN" --cc="$GCC" --emit=c "$f" > "$work/e$n.c" 2> "$work/err"; then
    bad "parameter $pd: refused"; sed 's/^/  /' "$work/err"; continue
  fi
  "$GCC" -std=gnu17 -O2 -w -o "$work/h$n" "$work/e$n.c" || { bad "parameter $pd: the output does not compile"; continue; }
  e=$("$work/h$n")
  "$BIN" --cc="$GCC" --emit=c "$work/e$n.c" > "$work/e2_$n.c" 2> /dev/null
  if [ "$g" != "$e" ]; then bad "parameter $pd: GCC returns $g for the original, $e for the output"
  elif ! cmp -s "$work/e$n.c" "$work/e2_$n.c"; then bad "parameter $pd: --emit=c is not a fixed point"
  else pass=$((pass + 1)); seen="$seen $g"; fi
done

# Both outcomes occur, or the probe proves nothing.
case "$seen" in *" 0"*) ;; *) bad "no case where GCC takes the attribute into account";; esac
case "$seen" in *" 1"*) ;; *) bad "no case where GCC optimises the access";; esac

# The placements GCC ignores silently: a warning here.
for src in 'int f(void) __attribute__((may_alias));' \
           'enum { A __attribute__((may_alias)) };' \
           'struct S { double a; }; typedef struct S T __attribute__((may_alias));'; do
  printf '%s\n' "$src" > "$work/w.c"
  if "$BIN" --cc="$GCC" "$work/w.c" > /dev/null 2> "$work/err" && grep -q 'attr.ignored' "$work/err"; then
    pass=$((pass + 1))
  else bad "no attr.ignored warning for: $src"; sed 's/^/  /' "$work/err"; fi
done

# Before the tag of a specifier without a body, GCC ignores every GNU
# attribute silently, even when the definition precedes or follows (#549):
# no warning here either (the cases above check that the type is unchanged).
for src in 'struct S { double a; }; struct __attribute__((may_alias)) S *p;' \
           'struct __attribute__((may_alias)) S *p; struct S { double a; };' \
           'union U { double a; }; union __attribute__((may_alias)) U *p;'; do
  printf '%s\n' "$src" > "$work/w.c"
  if "$BIN" --cc="$GCC" "$work/w.c" > /dev/null 2> "$work/err" && ! [ -s "$work/err" ]; then
    pass=$((pass + 1))
  else bad "a diagnostic where GCC ignores the attribute silently: $src"; sed 's/^/  /' "$work/err"; fi
done

echo "may_alias: $pass passed"
exit $fail
