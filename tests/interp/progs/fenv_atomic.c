/* gcc-flags: -frounding-math */
/* Floating compound assignment to atomic objects in the scope of #pragma STDC
   FENV_ACCESS ON: the read-modify-write rounds in the dynamic mode and
   raises its exceptions (the flag of the atomic node). */
#include <fenv.h>
#include <stdio.h>
#pragma STDC FENV_ACCESS ON
_Atomic double a = 1.0;
_Atomic float af = 1.0f;
volatile double three = 3.0;
int main(void) {
  double r[4]; float rf[4]; int ex[4];
  int modes[4] = {FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};
  for (int m = 0; m < 4; m++) {
    a = 1.0; af = 1.0f;
    fesetround(modes[m]);
    feclearexcept(FE_ALL_EXCEPT);
    a /= three;
    af += 1e-10;
    ex[m] = fetestexcept(FE_INEXACT) != 0;
    r[m] = a; rf[m] = af;
    fesetround(FE_TONEAREST);
  }
  for (int m = 0; m < 4; m++) printf("%a %a %d\n", r[m], (double)rf[m], ex[m]);
  return 0;
}
