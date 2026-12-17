/* gcc-flags: -frounding-math */
/* __builtin_rint in the scope of #pragma STDC FENV_ACCESS ON (#230): it
   rounds in the dynamic mode and raises inexact exactly when the result
   differs (C11 F.10.6.4); floor and rintf in each mode; trunc of a
   signalling NaN raises invalid, and copysign of one raises nothing. */
#include <fenv.h>
#include <stdio.h>
#pragma STDC FENV_ACCESS ON

static volatile double vs[] = { 2.5, -2.5, 0.25, -0.75, 3.0, 1e20 };

int main(void) {
  int modes[] = { FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO };
  for (int m = 0; m < 4; m++) {
    fesetround(modes[m]);
    for (int i = 0; i < 6; i++) {
      double x = vs[i];
      feclearexcept(FE_ALL_EXCEPT);
      double r = __builtin_rint(x);
      int ix = fetestexcept(FE_INEXACT) != 0;
      float rf = __builtin_rintf((float)x);
      double fl = __builtin_floor(x);
      fesetround(FE_TONEAREST);
      printf("%d %g %g %g %g %d\n", m, x, r, (double)rf, fl, ix);
      fesetround(modes[m]);
    }
  }
  fesetround(FE_TONEAREST);
  union { unsigned long long u; double d; } sn = { 0x7ff0000000000001ULL };
  volatile double snan = sn.d;
  feclearexcept(FE_ALL_EXCEPT);
  volatile double q = __builtin_trunc(snan);
  printf("%d\n", fetestexcept(FE_INVALID) != 0);
  feclearexcept(FE_ALL_EXCEPT);
  q = __builtin_copysign(snan, 1.0);
  int inv = fetestexcept(FE_INVALID) != 0;
  printf("%d %d\n", inv, q != q);
  return 0;
}
