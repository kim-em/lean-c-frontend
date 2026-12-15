/* Static initialisers of long double: constant folding (also of NaNs and
   infinities), aggregates, padding, and conversions to other types. The
   NaNs' representations, which C leaves unspecified, are compared with GCC's
   by the static data cross-check, not printed. */
#include <stdio.h>
#include "bits.h"
static long double a = 0.0L / 0.0L;
static long double b = -(0.0L / 0.0L);
static long double c = 1e4932L * 10;
static long double d = 1.0L / 3 + 2.0L / 3;
static long double e = (long double)0.1f + 0.1;
static double f = 0.1L;
static float g = 1.0L / 3;
static int h = 2.9L * 2;
static long double arr[3] = { [1] = 0.25L };
static struct { char c; long double v; int i; } st = { 'x', -3.5L, 9 };
static long double nans[2] = { __builtin_nanl(""), -__builtin_nanl("") };
int main(void) {
  printf("%d %d\n", a != a, b != b);
  pbits(c); pbits(d); pbits(e);
  printf("%a %a %d\n", f, (double)g, h);
  pbits(arr[0]); pbits(arr[1]); pbits(st.v);
  printf("%c %d\n", st.c, st.i);
  printf("%d %d\n", nans[0] != nans[0], nans[1] != nans[1]);
  return 0;
}
