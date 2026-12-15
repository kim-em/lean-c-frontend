/* expect-ub: fenv-access-off */
/* C11 7.6.1p2: a floating-point operation translated with FENV_ACCESS off
   that runs under a rounding mode other than the default has undefined
   behaviour. */
#include <fenv.h>
static volatile double one = 1.0, three = 3.0;
static double third(void) { return one / three; }
int main(void) {
  double r;
  {
#pragma STDC FENV_ACCESS ON
    fesetround(FE_DOWNWARD);
    r = third();
    fesetround(FE_TONEAREST);
  }
  return r > 0.0;
}
