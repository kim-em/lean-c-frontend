/* <math.h> included before #pragma STDC FENV_ROUND FE_TONEAREST (C23 7.6.2),
   and its classification and comparison macros called in the pragma's
   scope, as in fenv_round_math.c. */
#include <math.h>
#pragma STDC FENV_ROUND FE_TONEAREST
#include <float.h>
#include <stdio.h>
int main(void) {
  volatile float f1 = 1.0f, f2 = 2.0f;
  volatile double d1 = 1.0, d2 = 2.0, dn = __builtin_nan(""), dm = DBL_MIN / 4;
  volatile long double l1 = 1.0L, l2 = 2.0L, ln = __builtin_nanl(""), lm = LDBL_MIN / 4;
  printf("%d %d %d %d %d %d %d\n", isless(f1, f2), isless(d1, d2), isless(l1, l2),
         isunordered(l1, ln), isgreater(dn, d1), islessgreater(l2, l1), isgreaterequal(l1, l2));
  printf("%d %d %d %d %d %d\n", fpclassify(lm) == FP_SUBNORMAL, fpclassify(dm) == FP_SUBNORMAL,
         isinf(-1 / (l1 - l1)) != 0, isfinite(l2), isnan(ln) && !isnan(f1), isnormal(l1) && !isnormal(lm));
  printf("%a %La\n", d1 / 3, l1 / 3);
  return 0;
}
