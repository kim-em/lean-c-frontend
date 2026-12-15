/* emitc-allow: const.float-overflow */
/* Found by musl (tests/realcode/musl.sh, behind its long double
   exclusions: nanf.c, csinhf.c). `return NAN;` was printed
   `return _builtin_nanf("";`: the quiet NaN, a call, was marked as
   parenthesised, and the outer characters were dropped. And an infinity
   (printed as a division) as the left operand of `*` kept its parentheses,
   which the division it elaborates to does not get, so printing the output
   again changed it. */
#include <math.h>
#include <stdio.h>

static float quiet(void) { return NAN; }
static double quiet_d(void) { return __builtin_nan(""); }

static float scale(float y) { return INFINITY * y; }
static double scale_d(double y) { return 1e400 * y / 2.0; }

int main(void) {
  float q = quiet();
  printf("%d %d\n", isnan(q) != 0, isnan(quiet_d()) != 0);
  printf("%d %d\n", isinf(scale(2.0f)) != 0, scale(-1.0f) < 0);
  printf("%d\n", isinf(scale_d(3.0)) != 0);
  return 0;
}
