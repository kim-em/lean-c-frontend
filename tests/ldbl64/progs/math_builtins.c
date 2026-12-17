/* The <math.h> builtins on a binary64 long double (#230), against GCC
   (__builtin_roundl is in tests/ldbl64/roundings/: GCC lowers it to a call
   of the C library's x87 roundl). Printed as doubles: glibc's printf takes
   the x87 format for %Lg. */
#include <stdio.h>

static volatile long double vs[] = { 2.75L, -2.5L, 0.5L, -0.25L, 1e300L };

int main(void) {
  for (int i = 0; i < 5; i++) {
    long double x = vs[i];
    printf("%g %g %g %g %g %g\n", (double)__builtin_floorl(x), (double)__builtin_ceill(x),
           (double)__builtin_truncl(x), (double)__builtin_rintl(x),
           (double)__builtin_fabsl(x), (double)__builtin_copysignl(1.0L, x));
  }
  return 0;
}
