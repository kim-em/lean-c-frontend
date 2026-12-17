/* A local declared with `__typeof__` of a variably modified parameter that
   the output splits: its type shares the parameter's bounds, so it is not
   the parameter's split copy, which recomputes its own (#196). */
#include <stdio.h>
int g(int n, int (*q)[n]) { __typeof__(q) r = q; return r == 0; }
int h(int n, int (*q)[n]) { __typeof__(q) r = q; r++; return (int)(r - q) + (int)sizeof *r; }
int k(int n, int (**q)[n]) { __typeof__(*q) r = *q; __typeof__(q) s = q; return (int)sizeof *r + (s == q); }
int main(void) {
  int a[4];
  int (*p)[4] = &a;
  printf("%d %d %d\n", g(4, &a), h(4, &a), k(4, &p));
  return 0;
}
