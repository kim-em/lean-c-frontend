/* GNU __alignof__ of an indirection through a cast of a pointer addition
   whose offset is a mask or a product by 0, or an assignment of a constant
   under a conversion to _Bool (#555, Codex review), for `long *p`: the
   side effects are those GCC counts, so that a call of a `const` or
   `pure` function is folded away with the operation (`p + (cf () & 0)` is
   8, as `p + (f () & 0)` is 1); a comparison masked in `int` is moved out
   (1); `(_Bool)(i = 0)` keeps the assignment in place (8), `(_Bool)(i =
   1)` moves it out (1), in any type at least as wide as `int`; an addition
   of 0 beside an assignment GCC keeps in place leaves it there (8). GCC 14
   and 15, on both targets. The operands are not evaluated. */
#include <stdio.h>
long x[4], *p = x;
int i;
long l;
unsigned long ul;
int f(void);
int cf(void) __attribute__((const));
int pf(void) __attribute__((pure));
int f(void) { return 0; }
int cf(void) { return 0; }
int pf(void) { return 0; }
#define P(e) printf("%-44s %zu\n", #e, __alignof__(e))
int main(void) {
  P(*(char *)(p + (cf() & 0))); P(*(char *)(p + (pf() & 0)));
  P(*(char *)(p + (cf() * 0L))); P(*(char *)(p + (f() & 0)));
  P(*(char *)(p + ((i++ == 1) & 0))); P(*(char *)(p + ((i++ < 1) * 0L)));
  P(*(char *)(p + (_Bool)(i = 0))); P(*(char *)(p + (_Bool)(i = 1)));
  P(*(char *)(p + (_Bool)(l = 2))); P(*(char *)(p + (_Bool)(ul = 1)));
  P(*(char *)(p + (_Bool)(i++ & 0))); P(*(char *)(p + (_Bool)((i = 1) & 0)));
  P(*(char *)(p + (ul = 0) + 0));
  printf("%d %ld %lu\n", i, l, ul);
  return 0;
}
