/* The signs of NaNs decide the signs of zero parts of complex quotients
   (the recovery reads them with copysign): a NaN operand passes through an
   operation with its sign, and an invalid operation gives the target's
   default NaN (sign set on x86-64, clear on AArch64). */
#include <math.h>
#include <stdio.h>
#define C(x, y) __builtin_complex((double)(x), (double)(y))
#define CF(x, y) __builtin_complex((float)(x), (float)(y))
static void p(double _Complex z) {
  double re = __real__ z, im = __imag__ z;
  if (isnan(re)) printf("nan "); else printf("%a(%d) ", re, signbit(re) != 0);
  if (isnan(im)) printf("nan\n"); else printf("%a(%d)\n", im, signbit(im) != 0);
}
static void pf(float _Complex z) { p(z); }
int main(void) {
  volatile double n = NAN, mn = -NAN, inf = INFINITY, zero = 0.0;
  volatile float nf = NAN, inff = INFINITY;
  double gen = inf - inf, gen2 = zero * inf, gen3 = zero / zero;
  float genf = inff - inff;
  p(C(0.0, -0.0) / C(inf, n + 1.0));
  p(C(0.0, -0.0) / C(inf, mn + 1.0));
  p(C(0.0, -0.0) / C(inf, mn * 2.0));
  p(C(0.0, -0.0) / C(inf, gen));
  p(C(0.0, -0.0) / C(inf, gen2));
  p(C(0.0, -0.0) / C(inf, gen3));
  p(C(1.0, 2.0) / C(n, inf));
  p(C(-1.0, 2.0) / C(gen, -inf));
  p(C(inf, n) * C(1.0, mn));
  p(C(inf, gen) * C(-1.0, 2.0));
  p(C(gen, gen) * C(inf, 0.0));
  pf(CF(0.0f, -0.0f) / CF(inff, nf + 1.0f));
  pf(CF(0.0f, -0.0f) / CF(inff, genf));
  pf(CF(1.0f, -2.0f) / CF(genf, inff));
  pf(CF(inff, genf) * CF(-1.0f, 2.0f));
  return 0;
}
