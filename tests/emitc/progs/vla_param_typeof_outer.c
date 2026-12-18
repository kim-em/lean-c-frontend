/* A typeof operand that sets a bound of a parameter's type, followed by
   that parameter's outermost bound (#207): both are printed in the
   declarator, the operand first, so that they are evaluated before the
   bound of the later parameter, as in the original. The output named a
   bound of the body in the declarator, which GCC rejected. The body
   refers to the bound (the conversion of the null pointer), so the
   parameter is split. */
#include <stdio.h>
static char log_[32];
static int li;
static int m(int ch, int v) { log_[li++] = (char)ch; return v; }
static void show(void) { log_[li] = 0; printf("%s\n", log_); li = 0; }
int g(void *p, __typeof__(*(int (*)[m('a', 1)])p) a[1 + m('b', 2)], int (*r)[m('c', 3)]) {
  return a != 0;
}
int g2(int n, void *p, __typeof__(*(int (*)[m('a', n)])p) a[m('b', n)], int (*r)[m('c', n)]) {
  return (int)sizeof *a + (r != 0);
}
int main(void) {
  int x[64];
  printf("%d ", g(x, (void *)x, 0)); show();
  printf("%d ", g2(3, x, (void *)x, 0)); show();
  return 0;
}
