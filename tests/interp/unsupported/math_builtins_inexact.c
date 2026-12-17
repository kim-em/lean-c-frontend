/* expect-unsupported: fenv-flags */
/* Whether __builtin_floor raises inexact C17 leaves unspecified (F.10p7;
   the host's glibc does, for floor of 2.5), so a test of the flag after it
   is unsupported, not a guess (#230; docs/INTERP.md, Rounding to an
   integral value). */
#include <fenv.h>
#pragma STDC FENV_ACCESS ON

volatile double x = 2.5;

int main(void) {
  feclearexcept(FE_ALL_EXCEPT);
  volatile double r = __builtin_floor(x);
  (void)r;
  return fetestexcept(FE_INEXACT) != 0;
}
