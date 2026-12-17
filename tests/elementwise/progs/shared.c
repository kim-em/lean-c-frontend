/* A builtin in an inline definition that shares its assembler symbol with
   another function's external definition (Program.sharedFunctions): its
   --emit=c output calls the helper too. */
#include <stdio.h>
extern inline __attribute__((gnu_inline, always_inline)) double lo(double a, double b) {
  return __builtin_elementwise_minimum(a, b);
}
double lo_impl(double a, double b) __asm__("lo");
double lo_impl(double a, double b) { return __builtin_elementwise_minimum(b, a); }
int main(void) {
  volatile double x = 1.0, y = 2.0;
  printf("%g %g\n", lo(x, y), lo_impl(y, x));
  return 0;
}
