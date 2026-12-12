/* Extreme integer and floating values, in code and in static data. */
#include <stdio.h>
#include <limits.h>
#include <float.h>
static int imin = INT_MIN;
static long lmin = LONG_MIN;
static long long llmin = LLONG_MIN;
static unsigned long long umax = ULLONG_MAX;
static double dmin = DBL_MIN, dmax = DBL_MAX, sub = 4.9e-324, nz = -0.0;
static float fmin = FLT_MIN, fsub = 1e-45f, fneg = -3.25f;
static signed char scmin = SCHAR_MIN;
static short shmin = SHRT_MIN;
int main(void) {
  printf("%d %ld %lld %llu\n", imin, lmin, llmin, umax);
  printf("%d %d %d %d\n", INT_MIN, INT_MAX, scmin, shmin);
  printf("%a %a %a %g\n", dmin, dmax, sub, nz);
  printf("%a %a %a\n", (double)fmin, (double)fsub, (double)fneg);
  long long x = LLONG_MIN;
  unsigned u = UINT_MAX;
  printf("%lld %u %d\n", x + 1, u + 1, -INT_MAX - 1 == INT_MIN);
  switch (x) { case LLONG_MIN: printf("min\n"); break; }
  return (int)(umax & 0x3f);
}
