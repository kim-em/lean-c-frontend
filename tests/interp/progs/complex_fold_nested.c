/* A complex product or quotient left to run time stays there inside a larger
   constant expression in a function body: folding the enclosing expression
   does not fold it (docs/AST.md, Complex arithmetic). */
#include <math.h>
#include <stdio.h>
#define C(x, y) __builtin_complex((double)(x), (double)(y))
#define BIG C(1e308, 1e308)
static void p(double _Complex z) {
  double re = __real__ z, im = __imag__ z;
  if (isnan(re)) printf("nan "); else printf("%a ", re);
  if (isnan(im)) printf("nan\n"); else printf("%a\n", im);
}
int main(void) {
  /* BIG * BIG overflows, so it is computed at run time: inf - inf. */
  p(C(__real__(BIG * BIG), 0.0));
  p(C(0.0, __imag__(BIG * BIG)));
  p((BIG * BIG) * C(1.0, 0.0));
  p(C(1.0, 0.0) / (BIG * BIG));
  p(C(__real__(BIG * BIG) + 1.0, 2.0) * C(3.0, 4.0));
  p(C(1e-310, 0.5) * C(0.1, 0.0) + C(__real__(BIG / C(1e-310, 0.0)), 1.0));
  return 0;
}
