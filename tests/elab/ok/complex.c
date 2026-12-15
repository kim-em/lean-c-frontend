/* Complex types (milestone 14): types, constants, conversions, operators,
   parts and static initialisers. */
#include <complex.h>
float _Complex fz;
double _Complex dz = 1.0 + 2.0 * I;
_Complex double dz2 = CMPLX(3.0, -0.0);
__complex__ float fz2 = CMPLXF(1.5f, 2.5f);
long double _Complex ldz;
static double _Complex arr[2] = {1.0, __extension__ 2.0i};
struct s { char c; double _Complex z; float _Complex w; } sv = {1, __extension__ 3.0i, 2.0f};
static double _Complex prod = (1.0 + 2.0 * I) * (3.0 - 1.0 * I);
static double _Complex quot = 1.0 / (1.0 + 1.0 * I);
static const double re = __real__ (2.0 + 3.0 * I);
_Static_assert(sizeof(float _Complex) == 8 && _Alignof(float _Complex) == 4, "");
_Static_assert(sizeof(double _Complex) == 16 && _Alignof(double _Complex) == 8, "");
_Static_assert(sizeof(long double _Complex) == 2 * sizeof(long double), "");
double _Complex take(double _Complex a, float _Complex b, double c);
double _Complex take(double _Complex a, float _Complex b, double c) {
  double _Complex r = a * b + c;
  r -= c;
  r /= b;
  c *= a;
  int i = 3;
  i += a;
  _Bool flag = a;
  flag &= 1;
  r = -r;
  r = +r;
  double *pr = &__real__ r, *pi = &__imag__ r;
  *pr = *pi;
  __real__ r = __imag__ a;
  float f = __real__ b;
  f = __imag__ f;
  (void)__real__ i;
  if (r && !a) return r == a ? r : a != c;
  while (b) b = 0;
  return flag ? r : (double _Complex)(f + (float _Complex)i);
}
