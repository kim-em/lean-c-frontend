/* Outermost parameter bounds that stayed in the body, so that a later
   variably modified parameter's bound, which its declarator evaluates,
   came before them (#227): a size with a type name with bounds (printed
   in the declarator by that type name), and a bound that a `typeof`
   operand sets (`__typeof__ (*(int (*)[n]) p) a`, which the body referred
   to; printed as `__typeof__` of the operand). A cast's bounds are only
   the cast's: an implicit conversion of another operand to its type
   (`k6`, a comparison) keeps the bound in the body, as it has no name
   for the bound in a declarator. */
#include <stdio.h>
static char log_[32];
static int li;
static int m(int ch, int v) { log_[li++] = (char)ch; return v; }
static void show(void) { log_[li] = 0; printf("%s\n", log_); li = 0; }
int k1(int n, int a[sizeof (int[m('a', n)])], int (*r)[m('b', n)]) { return a != 0; }
int k2(int n, int a[sizeof (int (*[m('a', n)])[m('b', n)])], int (*r)[m('c', n)]) { return a != 0; }
int k3(int n, int (*p)[m('a', n)], int a[sizeof (int[m('b', n)])], int (*r)[m('c', n)]) { return 0; }
int k4(int n, void *p, __typeof__(*(int (*)[m('a', n)])p) a, int (*r)[m('b', n)]) { return a != 0; }
int k5(int n, void *p, const __typeof__(*(const int (*)[m('a', n)])p) a, int (*r)[m('b', n)]) {
  return a != 0;
}
int k6(int n, void *p, int a[1 + ((int (*)[m('a', 1)])p != (int (*)[n])p)]) { return a != 0; }
int main(void) {
  int x[64];
  printf("%d ", k1(2, x, 0)); show();
  printf("%d ", k2(2, x, 0)); show();
  printf("%d ", k3(2, 0, x, 0)); show();
  printf("%d ", k4(2, x, x, 0)); show();
  printf("%d ", k5(2, x, x, 0)); show();
  printf("%d ", k6(2, x, x)); show();
  return 0;
}
