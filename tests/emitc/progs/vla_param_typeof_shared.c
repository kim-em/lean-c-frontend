/* Later parameters whose types share an earlier variably modified
   parameter's bounds (`__typeof__ (*p) *q`): the output prints the shared
   bound as the earlier parameter's dimension, which elaborates back to the
   same bound, and does not evaluate the earlier size expression again
   (`n++`, #164). */
#include <stdio.h>
int h(int n, int (*p)[n], __typeof__(*p) *q) { return p == q; }
int h1(int n, int (*p)[n], __typeof__(p) q) { return (p == q) + (int)sizeof *q; }
int h2(int n, int m, int (*p)[n][m], __typeof__((*p)[0]) *q) { return (*p == q) + (int)sizeof *q; }
int h3(int n, int (*p)[n], __typeof__(*p) *q) { return (int)sizeof *q + (int)(q - p); }
int h5(int n, int (*p)[n++], __typeof__(*p) *q) { return n * 100 + (int)sizeof *q; }
int main(void) {
  int a[3], b[2][4], c[2][3];
  printf("%d %d\n", h(3, &a, &a), h1(3, &a, &a));
  printf("%d %d\n", h2(2, 4, &b, b), h3(3, c, c + 1));
  printf("%d\n", h5(3, &a, &a));
  return 0;
}
