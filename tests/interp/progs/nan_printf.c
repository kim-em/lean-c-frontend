/* printf of NaNs (decision 73b, docs/INTERP.md, Floating point): glibc
   prints a NaN's sign bit, and the interpreter prints it where C fixes it:
   NaNs from __builtin_nan, their negations, NaNs built from bits, fabs
   and copysign of them, of double and long double (a float argument is
   promoted to double, a conversion, whose NaN result's sign is free: not
   printed here). A NaN from an operation with a free result (0/0) has a
   free sign, and both signs are explored for it, also negated and copied
   through memory; fabs and copysign of it fix its sign. The expect file
   lists the four results of the last line. */
#include <stdio.h>
#include <string.h>
int main(void) {
  double a = __builtin_nan(""), b = -a;
  unsigned long long u = 0xfff0000000000001ull;
  double c;
  memcpy(&c, &u, 8);
  long double l = -__builtin_nanl(""), m = __builtin_fabsl(l);
  printf("%f %F %e %g %a %A\n", a, b, c, -c, __builtin_fabs(c), __builtin_copysign(a, -1.0));
  printf("%Lf %Lf %+f % f\n", l, m, a, a);
  volatile double z = 0.0;
  double q = z / z, r;
  memcpy(&r, &q, 8);
  printf("%f %f %f %f %f\n", -q, b, __builtin_fabs(q), __builtin_copysign(q, -1.0), r);
  return 0;
}
