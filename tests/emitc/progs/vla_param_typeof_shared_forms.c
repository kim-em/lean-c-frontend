/* Later parameters sharing an earlier parameter's bound where its
   dimension cannot be computed as `sizeof (*p) / sizeof (*p)[0]`: behind
   a function type, of elements of size 0, and through a volatile or
   atomic pointer, which the dimension would read. The output prints the
   shared type as `__typeof__` of a designator through null pointers,
   which reads nothing (#164 review). (A body that reads such a bound
   splits the parameter, whose bounds are then not recomputed behind a
   function type or an atomic pointer, as before.) */
#include <stdio.h>
static int a3[3];
static int (*get(void))[3] { return &a3; }
int f(int n, int (*(*p)(void))[n], __typeof__(p) q) { return n + (q() == p()); }
int g(int n, int (*p)[n][0], __typeof__(p) q, __typeof__(*p) *r) { return n + (q == p) + (r == p); }
int h(int n, int (*volatile p)[n], __typeof__(p) q) { return n + (q == p); }
int k(int n, int (*_Atomic p)[n], __typeof__(p) q) { return n + (q == p); }
int main(void) {
  int z[2][0];
  printf("%d %d\n", f(3, get, get), g(2, &z, &z, &z));
  printf("%d %d\n", h(3, &a3, &a3), k(3, &a3, &a3));
  return 0;
}
