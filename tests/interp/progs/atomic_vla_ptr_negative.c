#include <stdio.h>
/* #186: p += -1 on an _Atomic pointer to a variable length array moves p
   back by one row (C17 6.5.16.2p3, 6.5.6p8); the byte offset is negative. */
int f(int n) {
  int a[3][n];
  int (*_Atomic p)[n] = a + 2;
  p += -1;
  int r = p == a + 1;
  p -= 1;
  r += 2 * (p == a);
  p -= -2;
  r += 4 * (p == a + 2);
  p += -2;
  p++;
  r += 8 * (p == a + 1);
  return r;
}
int main(void) {
  printf("%d\n", f(2));
  return 0;
}
