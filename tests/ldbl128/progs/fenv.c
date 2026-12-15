/* gcc-flags: -frounding-math */
/* binary128 arithmetic, conversions and comparisons in the scope of
   #pragma STDC FENV_ACCESS ON (GCC calls its run-time library for them):
   rounded in the dynamic mode, with their exceptions. */
#include <fenv.h>
#include <stdio.h>
#include "bits.h"
#pragma STDC FENV_ACCESS ON
typedef __int128 i128;
typedef unsigned __int128 u128;
static const int modes[4] = {FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};
static void pd(double x) {
  union { double f; unsigned long long u; } v;
  v.f = x;
  printf("%016llx", v.u);
}
static void flags(void) {
  printf(" %d%d%d%d%d\n", fetestexcept(FE_INVALID) != 0, fetestexcept(FE_DIVBYZERO) != 0,
         fetestexcept(FE_OVERFLOW) != 0, fetestexcept(FE_UNDERFLOW) != 0, fetestexcept(FE_INEXACT) != 0);
  feclearexcept(FE_ALL_EXCEPT);
}
int main(void) {
  volatile long double one = 1.0L, three = 3.0L, big = 1.0e4932L, tiny = 0x1p-16382L;
  volatile long double zero = 0.0L, nan = __builtin_nanl(""), m = -0x1.5555555555555555555555555555p-2L;
  volatile double d = 0x1.123456789abcdp+0, dtiny = 0x1p-1060;
  volatile float f = 1.1f;
  volatile i128 wide = ((i128)1 << 100) + 1;
  volatile u128 uwide = ~(u128)0;
  volatile long double r;
  volatile double rd;
  volatile float rf;
  for (int i = 0; i < 4; i++) {
    fesetround(modes[i]);
    feclearexcept(FE_ALL_EXCEPT);
    r = one / three; pbits(r); flags();
    r = m * three; pbits(r); flags();
    r = big + big; pbits(r); flags();
    r = tiny * m; pbits(r); flags();
    r = one - one; pbits(r); flags();
    r = one / zero; pbits(r); flags();
    r = zero / zero; printf("%d", r != r); flags();
    r = one + tiny; pbits(r); flags();
    rd = (double)(one / three); pd(rd); flags();
    rd = (double)tiny; pd(rd); flags();
    rf = (float)m; pd(rf); flags();
    r = d; pbits(r); flags();
    r = f; pbits(r); flags();
    r = (long double)dtiny; pbits(r); flags();
    r = (long double)wide; pbits(r); flags();
    rd = (double)wide; pd(rd); flags();
    rf = (float)uwide; pd(rf); flags();
    r = (long double)uwide; pbits(r); flags();
    printf("%d", one < nan); flags();
    printf("%d", one == nan); flags();
    printf("%d", one <= three); flags();
  }
  fesetround(FE_TONEAREST);
  return 0;
}
