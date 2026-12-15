/* gcc-flags: -frounding-math */
/* An old-style definition with a float parameter in the scope of #pragma
   STDC FENV_ACCESS ON: the promoted argument is converted to float in the
   dynamic mode, raising inexact (the flag of the parameter). */
#include <fenv.h>
#include <stdio.h>
#pragma STDC FENV_ACCESS ON
float f(x) float x; { return x; }
double g(x) double x; { return x; }
int h();
int main(void) {
  volatile double third = 1.0 / 3.0;
  float r[4]; int ex[4];
  int modes[4] = {FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};
  for (int m = 0; m < 4; m++) {
    fesetround(modes[m]);
    feclearexcept(FE_ALL_EXCEPT);
    r[m] = f(third);
    ex[m] = fetestexcept(FE_INEXACT) != 0;
    fesetround(FE_TONEAREST);
  }
  for (int m = 0; m < 4; m++) printf("%a %d\n", (double)r[m], ex[m]);
  return g(0.0) != 0.0;
}
