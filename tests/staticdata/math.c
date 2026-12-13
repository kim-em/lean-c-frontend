#include <math.h>
double huge = HUGE_VAL, nhuge = -HUGE_VAL;
float inf = INFINITY, nan_ = NAN;
/* IEEE special values, folded as the target computes them: NaNs keep the
   first NaN operand (quiet, with its sign), invalid operations give the
   default NaN, and format conversions keep the sign and payload. */
double dnan = (double)__builtin_nanf(""), ndnan = -__builtin_nan("");
float fnan = __builtin_nan(""), nfnan = (float)-__builtin_nan("");
double twice_inf = __builtin_inf() * 2.0, ovf = 1e308 * 10.0, inf_sub = -__builtin_inf() + 1.0;
float finf = (float)1e300;
double zz = 0.0 / 0.0, nzz = 0.0 / -0.0, infinf = __builtin_inf() - __builtin_inf();
double inf0 = -__builtin_inf() * 0.0, infdiv = -__builtin_inf() / __builtin_inf();
double nan_a = -__builtin_nan("") + __builtin_nan(""), nan_b = __builtin_nan("") + -__builtin_nan("");
double nan_m = -1.0 * __builtin_nan(""), nan_s = 1.0 - -__builtin_nan("");
double div_inf = -1.0 / __builtin_inf(), div0 = -2.0 / 0.0;
int lt_inf = -__builtin_inf() < __builtin_inf(), nan_eq = __builtin_nan("") == __builtin_nan("");
int nan_ne = __builtin_nan("") != 1.0, nan_lt = __builtin_nan("") < 1.0, inf_gt = __builtin_inf() > 1e308;
_Bool nan_bool = __builtin_nan("");
/* Integer operators on the values of floating comparisons. */
int cmp_mul = (1.5 < 2.0) * 3, cmp_sum = (1.5 < 2.0) + (2.5 > 3.0) * 7 - (1.0 == 1.0);
