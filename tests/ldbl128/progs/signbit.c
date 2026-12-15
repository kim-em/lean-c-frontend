/* <math.h>'s classification of long double values, NaNs included: signbit
   reads only the sign (not a NaN's payload, which the interpreter does not
   enumerate). */
#include <math.h>
#include <stdio.h>
int main(void) {
  volatile long double z = 0.0L, one = 1.0L;
  long double n = __builtin_nanl(""), q = z / z, big = __LDBL_MAX__ * (one + one);
  printf("signbit %d %d %d %d %d %d\n", signbit(n) != 0, signbit(-n) != 0, signbit(q) != 0,
         signbit(-q) != 0, signbit(-z) != 0, signbit(-one) != 0);
  printf("isnan %d %d isinf %d %d isfinite %d %d\n", isnan(q), isnan(one), isinf(big) != 0,
         isinf(-big) != 0, isfinite(one), isfinite(big));
  printf("fpclassify %d %d %d %d %d\n", fpclassify(q) == FP_NAN, fpclassify(big) == FP_INFINITE,
         fpclassify(z) == FP_ZERO, fpclassify(__LDBL_MIN__ / 4) == FP_SUBNORMAL,
         fpclassify(one) == FP_NORMAL);
  printf("cmp %d %d %d %d\n", isless(one, big), isunordered(q, one), isgreater(q, one),
         islessgreater(z, one));
  return 0;
}
