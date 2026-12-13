/* __builtin_constant_p of floating and complex constant expressions: 1 for
   those GCC folds, 0 for a nonfinite result and for a complex product or
   quotient left to run time. */
#include <stdio.h>
#define C(x, y) __builtin_complex((double)(x), (double)(y))
int main(void) {
  printf("%d %d %d %d %d\n", __builtin_constant_p(1.0i), __builtin_constant_p(C(3.0, 4.0)),
         __builtin_constant_p(1.0 + 2.0), __builtin_constant_p(1.0i + 2.0),
         __builtin_constant_p(C(3.0, 4.0) * C(1.0, 2.0)));
  printf("%d %d %d %d\n", __builtin_constant_p(C(1e308, 1e308) * C(1e308, 1e308)),
         __builtin_constant_p(-1.0i), __builtin_constant_p((float _Complex)1.0i),
         __builtin_constant_p(__real__ 1.0i));
  printf("%d %d %d %d %d\n", __builtin_constant_p(1e308 * 10.0), __builtin_constant_p(0.0 / 0.0),
         __builtin_constant_p(C(1.0, 0) / C(0.0, 0.0)), __builtin_constant_p(C(1e-310, 0.5) * C(0.1, 0)),
         __builtin_constant_p(C(__builtin_inf(), 1) * C(1, 2)));
  return 0;
}
