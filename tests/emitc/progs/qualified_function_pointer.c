/* emitc-allow: conv.qualified-function-pointer */
/* The --emit=c round trip of qualified function types (#384), which no
   declarator spells: the output prints them as qualified `__typeof__` of
   the unqualified function type (`const __typeof__(int (int)) *p`), so
   that its declarations, structure members, parameters, return types,
   casts and pointers to pointers have the qualifiers of the original's,
   which GCC keeps as attributes (`const` as __attribute__((const)),
   `volatile` as __attribute__((noreturn))). Only functions that keep those
   promises are called through them, and the `volatile` call ends the
   program. */
#include <stdio.h>
#include <stdlib.h>
typedef int FT(int);
typedef void DT(int);
int inc(int x) { return x + 1; }
int sq(int x) { return x * x; }
void die(int code) { printf("die %d\n", code); exit(code); }
const FT *pc = inc;
const volatile FT *pcv;
const FT **ppc = &pc;
const FT *arr[2] = { inc, sq };
struct S { const FT *m; volatile DT *d; const FT *(*sel)(int); } s;
const FT *choose(int c) { return c ? arr[1] : arr[0]; }
int apply(const FT q, int x) { return q(x); }
int apply2(const FT **q, int x) { return (*q)(x) + (**q)(x); }
static const __typeof__(sq) *const csq = sq;
#define T(e, t) __builtin_types_compatible_p(__typeof__(e), t)
int main(void) {
  s.m = sq;
  s.d = die;
  s.sel = choose;
  const FT *local = (const FT *)sq;
  printf("%d %d %d %d\n", pc(1), apply(sq, 3), apply2(ppc, 4), s.sel(1)(5));
  printf("%d %d %d\n", local(6), csq(7), (*arr[0])(8));
  printf("%d %d %d\n", T(pc, const FT *), T(pcv, const volatile FT *), T(s.d, volatile DT *));
  printf("%d %d\n", T(choose, const FT *(int)), T(*ppc, const FT *));
  s.d(4);
  return 0;
}
