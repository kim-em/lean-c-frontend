/* gcc-flags: -frounding-math */
/* #pragma STDC FENV_ACCESS ON: floating-point operations round in the
   dynamic rounding mode that fesetround sets (C11 7.6.1, F.8.1). The
   operands are read from volatile objects, so that GCC (which ignores the
   pragma) does not fold them even with -frounding-math. */
#include <fenv.h>
#include <stdio.h>
#pragma STDC FENV_ACCESS ON

static volatile double one = 1.0, three = 3.0, tiny = 0x1p-1074, big = 0x1.fffffffffffffp+1023;
static volatile float onef = 1.0f, threef = 3.0f;
static volatile long long ll = 9007199254740993LL;
static volatile unsigned long long ull = 18446744073709551615ULL;
static volatile int i24 = 16777217;
static volatile double tenth = 0.1;

#define N 22
static double r[N];

static void ops(void) {
  int k = 0;
  r[k++] = one / three;
  r[k++] = -one / three;
  r[k++] = one + tiny;
  r[k++] = one - tiny;
  r[k++] = one - one;
  r[k++] = big + big;
  r[k++] = big * three;
  r[k++] = tiny / three;
  r[k++] = __builtin_sqrt(three);
  r[k++] = (float)tenth;
  r[k++] = (double)ll;
  r[k++] = (double)ull;
  r[k++] = (float)i24;
  r[k++] = onef / threef;
  r[k++] = (float)(onef / threef) * threef;
  double x = one;
  x /= three;
  r[k++] = x;
  float f = onef;
  f += tiny;
  r[k++] = f;
  double y = tenth;
  y++;
  r[k++] = y;
  y--;
  r[k++] = y;
  r[k++] = one / three > 0.3333333333333333;
  r[k++] = (one / three) * three == one;
  r[k++] = (long long)(one / three * 3e15);
}

int main(void) {
  int modes[4] = {FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};
  for (int m = 0; m < 4; m++) {
    if (fesetround(modes[m]) != 0) return 1;
    if (fegetround() != modes[m]) return 2;
    ops();
    fesetround(FE_TONEAREST);
    for (int k = 0; k < N; k++) printf("%a%c", r[k], k + 1 < N ? ' ' : '\n');
  }
  /* An unknown mode is refused, the mode (here not the default one)
     unchanged. */
  fesetround(FE_DOWNWARD);
  int refused = fesetround(-1) != 0;
  int kept = fegetround() == FE_DOWNWARD;
  fesetround(FE_TONEAREST);
  printf("%d %d\n", refused, kept);
  return 0;
}
