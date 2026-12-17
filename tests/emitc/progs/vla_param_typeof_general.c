/* `typeof` operands of variably modified type among the parameters that
   were left in the body, after the bounds of the later parameters, or
   whose declarator then named a bound the body sets, so that GCC rejected
   the output (#207): a cast to a type name with bounds of its own, which
   the declarator prints with the bounds' expressions, also when the body
   refers to the bounds (the parameter is split, and the body recomputes
   them from the incoming one's type); and a type name whose bound is
   behind a pointer, which contributes nothing to the size but is
   evaluated, also in a parameter's own bound. */
#include <stdio.h>
static char log_[32];
static int li;
static int m(int ch, int v) { log_[li++] = (char)ch; return v; }
static void show(void) { log_[li] = 0; printf("%s\n", log_); li = 0; }
int h3(int n, int (*p)[m('a', n)], __typeof__(*(int (*)[m('b', n)])p) *q, int (*r)[m('c', n)]) { return q != 0; }
int h5(int n, int (*p)[m('a', n)], __typeof__(p[m('b', 0)]) *q, __typeof__(*(int (*)[m('c', n)])p) *s,
       int (*r)[m('d', n)]) { return 0; }
int h6(int n, int (*p)[m('a', n)], __typeof__((int (*)[m('b', n)])p) q, int (*r)[m('c', n)]) { return 0; }
/* Split: the body reads the bounds. */
int h7(int n, int (*p)[m('a', n)], __typeof__(*(int (*)[m('b', n)])p) *q, int (*r)[m('c', n)]) {
  return sizeof *q;
}
int h8(int n, int (*p)[m('a', n)], __typeof__(*(int (*)[m('b', n)][m('c', n)])p) *q, int (*r)[m('d', n)]) {
  return sizeof *q + sizeof *p;
}
int h9(int n, int (*p)[m('a', n)], __typeof__(*(int (*)[m('b', n)])p) (*q)[m('c', n)], int (*r)[m('d', n)]) {
  return sizeof *q;
}
/* A bound behind a pointer in a type name. */
int j1(int n, int (*p)[m('a', n)], __typeof__(p[sizeof (int (*[m('b', n)])[m('c', n)]) / sizeof (int *) - 2]) *q,
       int (*r)[m('d', n)]) { return 0; }
int j2(int n, int (*p)[m('a', n)], int (*r)[sizeof (int (*[m('b', n)])[m('c', n)])], int (*s)[m('d', n)]) {
  return 0;
}
int main(void) {
  int a[2];
  printf("%d ", h3(2, &a, &a, &a)); show();
  printf("%d ", h5(2, &a, &a, &a, &a)); show();
  printf("%d ", h6(2, &a, &a, &a)); show();
  printf("%d ", h7(2, &a, &a, &a)); show();
  printf("%d ", h8(2, &a, 0, &a)); show();
  printf("%d ", h9(2, &a, 0, &a)); show();
  printf("%d ", j1(2, &a, 0, &a)); show();
  printf("%d ", j2(2, &a, 0, &a)); show();
  return 0;
}
