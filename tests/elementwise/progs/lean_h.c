/* lean.h (of the pinned Lean toolchain) uses the elementwise builtins when
   __has_builtin says they exist, and <math.h> fallbacks otherwise: with or
   without --elementwise-builtins, the program prints the same. */
#include <lean/lean.h>
#include <stdio.h>
#include <string.h>
static unsigned long long bits(double d) { unsigned long long u; memcpy(&u, &d, sizeof u); return u; }
int main(void) {
  volatile double z = 0.0, nz = -0.0, one = 1.0;
  double q = __builtin_nan("");
  double r1 = lean_float_minimum(z, nz);
  double r2 = lean_float_maximum(nz, z);
  double r3 = lean_float_minimum_number(q, one);
  double r4 = lean_float_maximum_number(one, q);
  double r5 = lean_float_minimum(q, one);
  printf("%llx %llx %g %g %d\n", bits(r1), bits(r2), r3, r4, r5 != r5);
  return 0;
}
