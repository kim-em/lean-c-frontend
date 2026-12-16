/* A statement expression of the shape --emit=c prints for a discarded
   operation with the fenvAccess flag, written in the source: its only
   operation with the flag is the implicit conversion of its assignment,
   double to float, of a constant that rounds upwards under FE_UPWARD and
   raises FE_INEXACT (PR #130: --emit=c printed the constant unprotected,
   and GCC folded the conversion rounding to nearest). */
#include <fenv.h>
#include <stdio.h>
static float r[2]; static int ex[2];
static void conv(int k) {
#pragma STDC FENV_ACCESS ON
  r[k] = ({ volatile float __lcf_fenv_r1; __lcf_fenv_r1 = 0x1.000001p0; __lcf_fenv_r1; });
}
int main(void) {
  int modes[2] = {FE_TONEAREST, FE_UPWARD};
  for (int k = 0; k < 2; k++) {
    fesetround(modes[k]);
    feclearexcept(FE_ALL_EXCEPT);
    conv(k);
    ex[k] = fetestexcept(FE_INEXACT) != 0;
    fesetround(FE_TONEAREST);
  }
  for (int k = 0; k < 2; k++) printf("%a %d\n", (double)r[k], ex[k]);
  return 0;
}
