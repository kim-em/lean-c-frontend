/* The <math.h> builtins on a binary64 long double (#230), against GCC:
   rintl, fabsl and copysignl, which GCC expands inline. The other
   roundings (roundl, floorl, ceill and truncl) are in
   tests/ldbl64/roundings/: GCC 15 lowers each of them to a call of the C
   library's, which on x86-64 glibc takes and returns the x87 format
   whatever -mlong-double-64 says, so GCC's own results are wrong there
   (GCC 11 and 14 expand floorl, ceill and truncl inline, GCC 15 does not).
   Printed as doubles: glibc's printf takes the x87 format for %Lg. */
#include <stdio.h>

static volatile long double vs[] = { 2.75L, -2.5L, 0.5L, -0.25L, 1e300L };

int main(void) {
  for (int i = 0; i < 5; i++) {
    long double x = vs[i];
    printf("%g %g %g\n", (double)__builtin_rintl(x), (double)__builtin_fabsl(x),
           (double)__builtin_copysignl(1.0L, x));
  }
  return 0;
}
