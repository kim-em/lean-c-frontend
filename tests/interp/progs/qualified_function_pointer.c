/* Calls through pointers to qualified function types (C17 6.7.3p9 leaves
   them undefined; GCC reads `const` as __attribute__((const)) and
   `volatile` as __attribute__((noreturn)), #384), with callees that keep
   those promises (a `const` callee without side effects, a `volatile` one
   that does not return), so that GCC's calls are the ordinary ones: through
   the pointer, `*p` and `(*p)(...)`, the conditional of two such pointers,
   a parameter, a structure member, an array element, a function declared
   with a qualified type, the conversions both ways, comparisons, casts,
   _Generic and __builtin_types_compatible_p. Only a function that does not
   return is called through a `volatile` one (GCC does not return from
   such a call even at -O0): the program ends in that call, which exits. */
#include <stdio.h>
#include <stdlib.h>
typedef int FT(int);
typedef void DT(int);
int inc(int x) { return x + 1; }
int dbl(int x) { return 2 * x; }
const FT sq;
int sq(int x) { return x * x; }
void die(int code) { printf("die %d\n", code); exit(code); }
const FT *pc = inc;
volatile FT *pv;
FT *pu = dbl;
const FT *tbl[] = { inc, dbl, sq, &sq };
struct S { const FT *m; volatile DT *d; } s = { sq, die };
int callq(const FT q, int x) { return q(x) + (*q)(x); }
const FT *pick(int c) { return c ? pc : (const FT *)pu; }
#define T(e, t) __builtin_types_compatible_p(__typeof__(e), t)
#define G(e) _Generic((e), FT *: 1, const FT *: 2, volatile FT *: 3, default: 4)
int main(void) {
  printf("%d %d %d\n", pc(1), (*pc)(2), (**pc)(3));
  pv = (volatile FT *)pu;
  FT *r = pc;
  printf("%d %d\n", r(5), (1 ? pc : pv)(6));
  printf("%d %d\n", callq(inc, 7), callq(sq, 3));
  printf("%d %d %d %d\n", tbl[0](1), tbl[1](1), tbl[2](3), tbl[3](4));
  printf("%d %d\n", s.m(5), pick(0)(5) + pick(1)(5));
  printf("%d %d %d\n", pc == inc, pc != pu, (FT *)pc == (FT *)tbl[0]);
  printf("%d %d %d\n", ((FT *)pc)(8), ((const FT *)pu)(8), ((FT *)(volatile FT *)sq)(8));
  printf("%d %d %d %d\n", G(pc), G(pv), G(pu), G(&sq));
  printf("%d %d %d %d\n", T(pc, const FT *), T(&*pc, const FT *), T(&sq, const FT *),
         T(1 ? pc : pu, FT *));
  pc = sq;
  printf("%d\n", pc(9));
  s.d(3);
  return 0;
}
