/* A typeof operand that sets a bound of a parameter's type over elements
   of size 0, when the body refers to the bound, so that the parameter is
   split (#207): the body cannot recompute the bound from the incoming
   parameter's type (its dimension is 0 / 0), so the declarator stores the
   bound's size to a thread-local object, which the body reads back. The
   output named a bound of the body in the declarator, which GCC
   rejected. */
#include <stdio.h>
struct E {};
static char log_[32];
static int li;
static int m(int ch, int v) { log_[li++] = (char)ch; return v; }
static void show(void) { log_[li] = 0; printf("%s\n", log_); li = 0; }
int h(int n, void *p, __typeof__(*(struct E (*)[m('a', n)])p) *q, int (*r)[m('b', n)]) {
  struct E (*z)[n + 0] = 0;
  return (int)sizeof *q + (int)sizeof *z + (q != 0);
}
int main(void) {
  int x[4];
  printf("%d ", h(2, x, (void *)x, 0)); show();
  printf("%d ", h(3, x, 0, 0)); show();
  return 0;
}
