/* gcc-flags: -frounding-math */
/* needs-gcc: 12 */
/* Complex products and quotients in the scope of #pragma STDC FENV_ACCESS
   ON, which GCC computes by calls of its run-time library: rounded in the
   dynamic mode, with their exceptions (for finite operands; GCC 11 divides
   double _Complex values without scaling, docs/INTERP.md). */
#include <fenv.h>
#include <stdio.h>
#pragma STDC FENV_ACCESS ON
static volatile double _Complex a = 1.0 + 3.0i, b = 0.1 - 7.0i, c = 1e300 + 1e-300i, t = 0x1p-1060 + 0x1p-1070i;
static volatile float _Complex fa = 1.0f + 3.0f * 1.0if, fb = 0.1f - 7.0f * 1.0if, fc = 1e30f + 1e-30f * 1.0if;
static volatile double re = 0.3;
#define N 12
static double _Complex r[N];
static float _Complex fr[N];
static int ex[N];
static int flags(void) {
  int e = (fetestexcept(FE_INVALID) != 0) * 16 + (fetestexcept(FE_DIVBYZERO) != 0) * 8 +
    (fetestexcept(FE_OVERFLOW) != 0) * 4 + (fetestexcept(FE_UNDERFLOW) != 0) * 2 + (fetestexcept(FE_INEXACT) != 0);
  feclearexcept(FE_ALL_EXCEPT);
  return e;
}
static void ops(void) {
  int k = 0;
  feclearexcept(FE_ALL_EXCEPT);
  r[k] = a * b; ex[k++] = flags();
  r[k] = a / b; ex[k++] = flags();
  r[k] = c * c; ex[k++] = flags();
  r[k] = a / c; ex[k++] = flags();
  r[k] = t * b; ex[k++] = flags();
  r[k] = re / b; ex[k++] = flags();
  r[k] = b / t; ex[k++] = flags();
  fr[k] = fa * fb; ex[k++] = flags();
  fr[k] = fa / fb; ex[k++] = flags();
  fr[k] = fc * fc; ex[k++] = flags();
  fr[k] = fa / fc; ex[k++] = flags();
  fr[k] = (float)re / fb; ex[k++] = flags();
}
int main(void) {
  int modes[4] = {FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};
  for (int m = 0; m < 4; m++) {
    fesetround(modes[m]);
    ops();
    fesetround(FE_TONEAREST);
    for (int k = 0; k < 7; k++) printf("%a %a %d\n", __real__ r[k], __imag__ r[k], ex[k]);
    for (int k = 7; k < N; k++) printf("%a %a %d\n", (double)__real__ fr[k], (double)__imag__ fr[k], ex[k]);
  }
  return 0;
}
