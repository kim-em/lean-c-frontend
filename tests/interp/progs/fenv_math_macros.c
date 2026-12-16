/* gcc-flags: -frounding-math */
/* <math.h>'s classification and comparison macros, included before
   #pragma STDC FENV_ACCESS ON, called in its scope in the four rounding
   modes on float, double and long double values: the frontend's header
   functions that implement them compute in the dynamic mode, and raise no
   exception (the comparisons are quiet, C11 7.12.14). */
#include <math.h>
#include <fenv.h>
#include <float.h>
#include <stdio.h>
#pragma STDC FENV_ACCESS ON
int main(void) {
  static const int modes[] = { FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO };
  volatile float f1 = 1.0f, f2 = 2.0f;
  volatile double d1 = 1.0, d2 = 2.0, dn = __builtin_nan(""), dm = DBL_MIN / 4;
  volatile long double l1 = 1.0L, l2 = 2.0L, ln = __builtin_nanl(""), lm = LDBL_MIN / 4;
  int r[4][16];
  feclearexcept(FE_ALL_EXCEPT);
  for (int i = 0; i < 4; i++) {
    fesetround(modes[i]);
    int k = 0;
    r[i][k++] = isless(f1, f2);
    r[i][k++] = isless(d1, d2);
    r[i][k++] = isless(l1, l2);
    r[i][k++] = isgreaterequal(l2, l1);
    r[i][k++] = islessgreater(l1, l1);
    r[i][k++] = isunordered(l1, ln);
    r[i][k++] = isless(ln, l1);
    r[i][k++] = isgreater(dn, d1);
    r[i][k++] = fpclassify(lm) == FP_SUBNORMAL;
    r[i][k++] = fpclassify(dm) == FP_SUBNORMAL;
    r[i][k++] = isinf(-1 / (l1 - l1)) != 0;
    r[i][k++] = isfinite(l2);
    r[i][k++] = isnan(ln) && !isnan(f1);
    r[i][k++] = isnormal(l1) && !isnormal(lm);
    r[i][k++] = signbit(-l1) != 0;
    r[i][k++] = fetestexcept(FE_INVALID) != 0;
    feclearexcept(FE_ALL_EXCEPT);
  }
  fesetround(FE_TONEAREST);
  for (int i = 0; i < 4; i++) {
    for (int k = 0; k < 16; k++) printf("%d", r[i][k]);
    printf("\n");
  }
  return 0;
}
