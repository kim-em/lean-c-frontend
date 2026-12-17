/* expect-ub: fenv-access-off */
/* C11 7.6.1p2: __builtin_rint translated with FENV_ACCESS off and run in a
   rounding mode other than the default has undefined behaviour, as any
   floating-point operation does (#230). */
#include <fenv.h>
static volatile double x = 2.5;
static double r(void) { return __builtin_rint(x); }
int main(void) {
  {
#pragma STDC FENV_ACCESS ON
    fesetround(FE_UPWARD);
  }
  return (int)r();
}
