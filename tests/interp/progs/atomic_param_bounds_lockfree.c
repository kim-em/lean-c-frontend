/* Lock-free atomic operations with constant orders in the size expressions
   of a definition's parameters, evaluated on entry: lowered as in a
   function (they need no temporary objects; those that do are not
   supported, tests/elab/fail/atomic-param-bound.c). */
#include <stdio.h>
long a = 3;
_Atomic int c = 1;
int f(int b[__atomic_load_n(&a, 5)], int (*d)[__atomic_fetch_add(&a, 1, 5)]) {
  return (int)sizeof *d;
}
int g(int (*d)[c++]) { return (int)sizeof *d; }
int main(void) {
  int x[3], y[3];
  int r = f(x, &y);
  printf("%d %ld\n", r, a);
  int z[1];
  int s = g(&z);
  printf("%d %d\n", s, c);
  return 0;
}
