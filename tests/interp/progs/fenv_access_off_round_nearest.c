/* gcc-flags: -frounding-math */
/* In the scope of #pragma STDC FENV_ACCESS ON, a block and a function body
   that begin with FENV_ACCESS OFF and then FENV_ROUND FE_TONEAREST (C23
   7.6.2), and have floating-point operations without the flag: the
   --emit=c output keeps OFF before FE_TONEAREST (which may not be in the
   scope of ON), so it elaborates again, and is a fixed point (#198). */
#include <fenv.h>
#include <stdio.h>
#pragma STDC FENV_ACCESS ON
double f(double x) {
  double y = x / 3;
  {
#pragma STDC FENV_ACCESS OFF
#pragma STDC FENV_ROUND FE_TONEAREST
    double z = x * 0.5;
    y = y + z;
  }
  return y;
}
double g(double x) {
#pragma STDC FENV_ACCESS OFF
#pragma STDC FENV_ROUND FE_TONEAREST
  double z = x / 5;
  return z + 1;
}
int main(void) {
  volatile double one = 1.0;
  fesetround(FE_UPWARD);
  double u = one / 3;
  fesetround(FE_TONEAREST);
  printf("%a %a %a\n", f(one), g(one), u);
  return 0;
}
