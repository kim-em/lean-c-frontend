/* A call of a non-void function that returns without a value is defined
   when its value is not used (C11 6.9.1p12). */
#include <stdio.h>
double f(int x) { if (x) return 1.5; }
int main(void) {
  f(0);
  (void)f(0);
  printf("%g\n", f(1));
  return 0;
}
