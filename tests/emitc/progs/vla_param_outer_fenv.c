/* Outermost parameter bounds with floating-point operations in the scope
   of #pragma STDC FENV_ACCESS ON (#227): printed in their declarators, so
   that they are evaluated before the bounds of later variably modified
   parameters, as in the original; a division whose value is discarded is
   stored to a file-scope volatile object there (a declarator cannot hold
   a statement expression). */
#pragma STDC FENV_ACCESS ON
#include <stdio.h>
static char log_[32];
static int li;
static int m(int ch, int v) { log_[li++] = (char)ch; return v; }
static void show(void) { log_[li] = 0; printf("%s\n", log_); li = 0; }
int k1(double d, int a[m('a', (int)(d * 2.0))], int (*r)[m('b', 1)]) { return a != 0; }
int k2(double d, int a[((void)(1.0 / d), m('a', 2))], int (*r)[m('b', 1)]) { return a != 0; }
int k3(double d, int (*r)[((void)(1.0 / d), m('a', 2))]) { return (int)sizeof *r; }
int main(void) {
  int x[64];
  printf("%d ", k1(2.0, x, 0)); show();
  printf("%d ", k2(2.0, x, 0)); show();
  printf("%d ", k3(2.0, 0)); show();
  return 0;
}
