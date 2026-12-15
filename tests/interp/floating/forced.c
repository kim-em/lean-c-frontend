/* expect-floating: forced */
/* Arithmetic, conversions, sqrt and sign operations whose results are
   determined: no NaN is produced and no operand is a signalling NaN. */
static double g = 1.0 / 3.0;
static float h = 1e300;            /* rounds to infinity: forced */
static double ninf = -(1.0 / 0.0); /* infinity, not a NaN */
int main(void) {
  volatile double x = 2.0, z = 0.0;
  double y = __builtin_sqrt(x) * g - x / 7;
  float f = (float)y + h;
  double q = x / z;                /* infinity */
  int big = 1e10 > y;
  if (z != 0) y = z / z;           /* not executed */
  return (f > 0) + (q > ninf) + big + (int)__builtin_fabs(-y) - 3;
}
