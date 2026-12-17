/* gcc-flags: -frounding-math */
/* In the scope of a file-scope #pragma STDC FENV_ROUND FE_TONEAREST (C23
   7.6.2), function bodies and blocks that begin with FENV_ROUND FE_DYNAMIC
   and then FENV_ACCESS ON, before declarations (#171): the --emit=c output
   keeps FE_DYNAMIC before the FENV_ACCESS pragma it prints from the flags
   (and prints none at file scope, where FE_TONEAREST is in effect), so it
   elaborates again, and is a fixed point. */
#pragma STDC FENV_ROUND FE_TONEAREST
#include <fenv.h>
#include <stdio.h>
double g(double x) {
#pragma STDC FENV_ROUND FE_DYNAMIC
#pragma STDC FENV_ACCESS ON
  volatile double y = x * 3;
  return y / 7;
}
double h(double x) {
  double z = 1;
  {
#pragma STDC FENV_ROUND FE_DYNAMIC
#pragma STDC FENV_ACCESS ON
    double w = x / 3;
    z = w + ({
#pragma STDC FENV_ACCESS OFF
      x / 5; });
  }
  return z / 4;
}
int main(void) {
  volatile double one = 1.0;
  double n = g(one), hn = h(one);
  fesetround(FE_UPWARD);
  double u = g(one);
  fesetround(FE_DOWNWARD);
  double d = g(one);
  fesetround(FE_TONEAREST);
  printf("%a %a %a %a\n", n, u, d, hn);
  return u > d ? 0 : 1;
}
