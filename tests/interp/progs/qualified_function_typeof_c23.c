/* lean-cfront: -std=c23 */
/* C23 `typeof` and `typeof_unqual`, unlike `__typeof__`, give a qualified
   function type and a pointer to one as GCC 14 does (#384): without the
   function's qualifiers, and for the pointer without its own (`typeof` of
   a `const FT *const` is a modifiable `FT *`). A pointer to a pointer to
   one keeps them. */
#include <stdio.h>
typedef int FT(int);
int inc(int x) { return x + 1; }
int dbl(int x) { return 2 * x; }
const FT *const cx = inc;
const FT *pc = inc;
const FT **ppc = &pc;
#define T(t, u) __builtin_types_compatible_p(t, u)
int main(void) {
  typeof(cx) a = inc;
  a = dbl;
  typeof_unqual(cx) b = dbl;
  typeof(*pc) *c = inc;
  printf("%d %d %d\n", a(3), b(4), c(5));
  printf("%d %d %d %d\n", T(typeof(pc), FT *), T(__typeof__(pc), const FT *),
         T(typeof(const FT) *, FT *), T(__typeof__(const FT) *, const FT *));
  printf("%d %d\n", T(typeof(ppc), const FT **), T(typeof_unqual(pc), FT *));
  return a(1) + (*ppc)(1);
}
