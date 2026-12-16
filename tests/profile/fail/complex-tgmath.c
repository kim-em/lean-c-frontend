/* expect: profile.complex */
/* <tgmath.h>'s macros on real arguments, and on a complex one. Under a
   profile that rejects long double as well, their expansion in this file
   does not spell long double (#119). */
#include <tgmath.h>
double f(double x, float y) { return sqrt(x) + pow(x, y) + fabs(y) + fma(x, y, 1) + exp(2); }
double g(double _Complex z) { return creal(z) + creal(sqrt(z)); }
