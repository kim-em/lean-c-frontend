/* gcc-flags: -frounding-math */
/* The rounding of __builtin_rint under FENV_ACCESS ON reads the dynamic
   mode when it happens, after its operand is evaluated, and the call of a
   sibling operand that changes the mode may come before or after it
   (#230): rint(2.25) is 2 or 3, both allowed (the .expect file). */
#include <fenv.h>
#include <stdio.h>
#pragma STDC FENV_ACCESS ON

static double operand(void) { return 2.25; }
static double upward(void) { fesetround(FE_UPWARD); return 0.0; }

int main(void) {
  double r = __builtin_rint(operand()) + upward();
  fesetround(FE_TONEAREST);
  printf("%g\n", r);
  return 0;
}
