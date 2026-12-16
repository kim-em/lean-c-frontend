/* emitc-target: x86_64-linux. x87 long double: NaNs and infinities. An invalid operation gives a NaN,
   a NaN operand a NaN, and NaNs convert to NaNs; which NaN (its sign and
   payload) is not printed, since C does not determine it. */
#include <float.h>
#include <math.h>
#include <stdio.h>
int main(void) {
  volatile long double z = 0, inf = __builtin_infl(), qn = __builtin_nanl(""), one = 1;
  long double r[] = { z / z, inf - inf, inf * z, qn + one, one * qn,
                      (long double)__builtin_nan(""), (long double)__builtin_nanf(""), -qn,
                      inf / inf };
  for (unsigned i = 0; i < sizeof r / sizeof r[0]; i++)
    printf("%d %d %d\n", isnan(r[i]), r[i] == r[i], isnan((double)r[i]) && isnan((float)r[i]));
  printf("%d %d %d\n", isinf(inf + 1e4000L), isinf(-inf * 2), signbit(-inf) != 0);
  printf("%d %d\n", signbit(-qn) != signbit(qn), signbit(-(-qn)) == signbit(qn));
  printf("%Lg %Lg %d\n", inf, -inf, (int)isnan(__builtin_nanl("")));
  return 0;
}
