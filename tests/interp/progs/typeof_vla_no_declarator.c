/* A declaration without declarators evaluates the size expressions its
   specifiers write, as in GCC 14 (#447): `__typeof__(int[n++]);`
   increments `n`, and `__typeof__(int[n]);` sets no identifier's bounds,
   so a jump past it is allowed. */
#include <stdio.h>
static int jump(int n, int k) {
  if (k) goto L;
  __typeof__(int[n++]);
L:
  switch (k) {
    __typeof__(int[n]);
  case 1: n += 10;
  }
  return n;
}
int main(void) {
  int n = 4;
  __typeof__(int[n++]);
  __typeof__(int (*)[n++]) const;
  _Atomic(int (*)[n++]);
  printf("%d %d %d\n", n, jump(1, 0), jump(1, 1));
  return 0;
}
