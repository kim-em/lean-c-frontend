/* Function types where one has a prototype are compatible when the
   prototype has no ellipsis and its parameter types are unchanged by the
   default argument promotions (C11 6.7.6.3p15). */
#include <stdio.h>
static int twice(int x) { return 2 * x; }
static int apply(int (*g)(int), int v) { return g(v); }
int old();
int old(a, b) int a; double b; { return a + (int)b; }
int main(void) {
  int (*c)(int (*)(), int) = (int (*)(int (*)(), int))apply;
  int (*o)(int, double) = old;
  printf("%d %d %d\n", c((int (*)())twice, 21), o(1, 2.5), old(3, 4.0));
  return 0;
}
