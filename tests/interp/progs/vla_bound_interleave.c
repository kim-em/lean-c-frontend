/* The size expression of a type name is an ordinary subexpression (#161):
   the call of h may come between those of f and g (C11 6.5.2.2p10). */
#include <stdio.h>
static int f(void) { putchar('f'); return 1; }
static int g(void) { putchar('g'); return 1; }
static int h(void) { putchar('h'); return 1; }
int main(void) {
  unsigned long s = sizeof (int[f() + g()]) + h();
  printf(" %lu\n", s);
  return 0;
}
