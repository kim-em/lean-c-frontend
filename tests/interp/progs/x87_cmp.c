/* emitc-target: x86_64-linux. x87 long double: comparisons (NaNs unordered, -0 == +0), the usual
   arithmetic conversions with float, double and integers, conditional
   operators, and the <math.h> classification and comparison macros. */
#include <float.h>
#include <math.h>
#include <stdio.h>
int main(void) {
  volatile long double z = 0, nz = -0.0L, one = 1, nan = __builtin_nanl(""), inf = __builtin_infl();
  volatile long double tm = LDBL_TRUE_MIN, mx = LDBL_MAX, t = 0.1L;
  printf("%d %d %d %d %d %d\n", z == nz, z < nz, nan == nan, nan != nan, nan < one, nan >= one);
  printf("%d %d %d %d\n", t == 0.1, t > 0.1, t < 0.1f, (double)t == 0.1);
  printf("%d %d %d %d\n", inf > mx, -inf < -mx, tm > 0, tm / 2 == 0);
  printf("%d %d %d\n", one == 1, one + 0x1p-63L > 1, one + 0x1p-64L > 1);
  printf("%d %d %d %d\n", 9007199254740993LL == (long double)9007199254740993LL,
         (double)9007199254740993LL == (long double)9007199254740993LL,
         (long double)18446744073709551615ULL == 18446744073709551615.0L, -1 < z);
  printf("%d %d %d %d %d\n", fpclassify(z), fpclassify(tm), fpclassify(one), fpclassify(inf), fpclassify(nan));
  printf("%d %d %d %d %d %d\n", isnan(nan), isinf(-inf), isfinite(mx), isnormal(tm), !!signbit(nz), !!signbit(one));
  printf("%d %d %d %d %d %d\n", isgreater(one, z), isless(nan, one), isunordered(nan, z),
         islessgreater(z, nz), isgreaterequal(inf, inf), islessequal(tm, z));
  long double c = one > z ? one : z;
  printf("%d %d\n", c == 1, (one ? 2 : 3));
  return 0;
}
