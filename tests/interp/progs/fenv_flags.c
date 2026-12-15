/* gcc-flags: -frounding-math */
/* #pragma STDC FENV_ACCESS ON: the floating-point exception flags that
   operations raise are observable with fetestexcept (C11 7.6.2, F.8.1),
   cleared with feclearexcept and raised with feraiseexcept. */
#include <fenv.h>
#include <stdio.h>
#pragma STDC FENV_ACCESS ON

static volatile double zero = 0.0, one = 1.0, three = 3.0, two = 2.0, nan_, minus = -1.0;
static volatile double big = 0x1.fffffffffffffp+1023, small = 0x1p-1022;
static volatile float bigf = 0x1.fffffep+127f;
static volatile long long odd = 9007199254740993LL;

static const int excs[5] = {FE_INVALID, FE_DIVBYZERO, FE_OVERFLOW, FE_UNDERFLOW, FE_INEXACT};

static void show(const char *what) {
  int e = fetestexcept(FE_ALL_EXCEPT);
  printf("%s:", what);
  for (int k = 0; k < 5; k++) printf(" %d", (e & excs[k]) != 0);
  printf("\n");
  feclearexcept(FE_ALL_EXCEPT);
}

int main(void) {
  volatile double r;
  volatile float rf;
  volatile int b;
  nan_ = zero / zero;
  feclearexcept(FE_ALL_EXCEPT);
  show("none");
  r = one + two; show("exact");
  r = one / three; show("inexact");
  r = one / zero; show("divbyzero");
  r = zero / zero; show("invalid 0/0");
  r = __builtin_sqrt(minus); show("invalid sqrt");
  r = big * two; show("overflow");
  r = small / three; show("underflow");
  r = small / two; show("exact subnormal");
  rf = big; show("overflow to float");
  r = bigf; show("widening");
  r = odd; show("inexact from long long");
  b = nan_ < one; show("invalid <");
  b = nan_ == one; show("quiet ==");
  b = nan_ != nan_; show("quiet !=");
  r = nan_ + one; show("quiet NaN operand");
  feraiseexcept(FE_OVERFLOW | FE_INEXACT); show("feraiseexcept");
  feraiseexcept(FE_DIVBYZERO);
  feclearexcept(FE_DIVBYZERO | FE_INEXACT);
  show("feclearexcept");
  r = one / three;
  printf("%d %d\n", fetestexcept(FE_INEXACT) != 0, fetestexcept(FE_INVALID) != 0);
  return 0;
}
