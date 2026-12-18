/* Outermost parameter bounds with floating-point operations in the scope
   of #pragma STDC FENV_ACCESS ON (#227): printed in their declarators, so
   that they are evaluated before the bounds of later variably modified
   parameters, as in the original; a division whose value is discarded is
   stored to a file-scope volatile object there (a declarator cannot hold
   a statement expression). The typeof operands of #207 under the pragma
   likewise: a conversion used as a subscript, and a discarded division.
   Each discarded operation has its own object: two in unsequenced
   arguments (k4) wrote one object unsequenced when they shared one per
   type (Codex review of #227). */
#pragma STDC FENV_ACCESS ON
#include <stdio.h>
static char log_[32];
static int li;
static int m(int ch, int v) { log_[li++] = (char)ch; return v; }
static void show(void) { log_[li] = 0; printf("%s\n", log_); li = 0; }
int k1(double d, int a[m('a', (int)(d * 2.0))], int (*r)[m('b', 1)]) { return a != 0; }
int k2(double d, int a[((void)(1.0 / d), m('a', 2))], int (*r)[m('b', 1)]) { return a != 0; }
int k3(double d, int (*r)[((void)(1.0 / d), m('a', 2))]) { return (int)sizeof *r; }
static int two(int a, int b) { return m('x', a + b); }
int k4(double d, int a[two(((void)(1.0 / d), 1), ((void)(2.0 / d), 2))], int (*r)[m('b', 1)]) { return a != 0; }
int t1(double d, int n, int (*p)[m('a', n)], __typeof__(p[m('b', (int)(d * 0.5))]) *q, int (*r)[m('c', n)]) {
  return (int)sizeof *q;
}
int t2(double d, int n, int (*p)[m('a', n)], __typeof__(p[((void)(1.0 / d), m('b', 0))]) *q, int (*r)[m('c', n)]) {
  return (int)sizeof *q;
}
int main(void) {
  int x[64];
  printf("%d ", k1(2.0, x, 0)); show();
  printf("%d ", k2(2.0, x, 0)); show();
  printf("%d ", k3(2.0, 0)); show();
  printf("%d ", k4(2.0, x, 0)); show();
  /* (`p` points to rows of 3 ints that the subscripts reach.) */
  printf("%d ", t1(2.0, 3, (int (*)[3])x, 0, 0)); show();
  printf("%d ", t2(2.0, 3, (int (*)[3])x, 0, 0)); show();
  return 0;
}
