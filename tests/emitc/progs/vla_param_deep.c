/* Definitions' parameters whose variable length array is behind more than
   one pointer, bounded by a file-scope object or by an earlier parameter,
   and whose bodies refer to the bounds: the output sets each bound in the
   body from the incoming parameter's type without reading what the
   parameter points to (`*(0 ? *q_in : 0)`, which neither GCC nor the
   frontend dereferences), and the output is a fixed point (#182). */
#include <stdio.h>
int n = 3;
int f(int (**q)[n]) { return sizeof **q; }
int g(int (**q)[n]) { n = 10; return sizeof **q + (int)sizeof (int[n]); }
int h(int m, int (***q)[m + n]) { m = 0; return sizeof ***q + m; }
int k(int (*(*q)[2])[n], int (*r)[sizeof *(*q)[0]]) { return sizeof *(*q)[1] + sizeof *r; }
int main(void) {
  int a[3], b[5][3], c[5];
  int (*p)[n] = &a, (**pp)[n] = &p;
  int (*ps[2])[n] = { &a, b };
  printf("%d %d\n", f(&p), f(pp));
  printf("%d\n", g(&p));
  n = 3;
  int (*pc)[2 + n] = &c, (**pq)[2 + n] = &pc;
  printf("%d\n", h(2, &pq));
  printf("%d\n", k(&ps, 0));
  return 0;
}
