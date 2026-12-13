/* Complex values (milestone 14): constants, conversions, the mixed
   real/complex operations, parts, comparisons, compound assignment,
   arguments, returns, variadic arguments and static data. Every result here
   is exact, so it does not depend on GCC's multiplication and division
   algorithms beyond the special cases they share. */
#include <complex.h>
#include <math.h>
#include <stdarg.h>
#include <stdio.h>

static void pd(const char *what, double _Complex z) {
  double re = creal(z), im = cimag(z);
  printf("%s: ", what);
  if (isnan(re)) printf("nan"); else printf("%a", re);
  printf(" ");
  if (isnan(im)) printf("nan"); else printf("%a", im);
  printf("\n");
}
static void pf(const char *what, float _Complex z) { pd(what, z); }

static double _Complex gz = 1.0 + 2.0 * I;
static float _Complex gf = CMPLXF(-1.5f, 0.25f);
static double _Complex garr[3] = {1.0, __extension__ 2.0i, CMPLX(3.0, -0.0)};
struct pair { char c; double _Complex z; float _Complex w; };
static struct pair gp = {7, __extension__ 3.0i, 2.0f};
static double _Complex gprod = (1.0 + 2.0 * I) * (3.0 - 1.0 * I);
static double _Complex gquot = 1.0 / (1.0 + 1.0 * I);
static double _Complex gneg = -(0.0 + 0.0 * I);

static double _Complex twice(double _Complex z) { return z + z; }
static float _Complex swapf(float _Complex z) { return CMPLXF(cimagf(z), crealf(z)); }
static double sum(int n, ...) {
  va_list ap;
  va_start(ap, n);
  double s = 0;
  for (int i = 0; i < n; i++) {
    double _Complex z = va_arg(ap, double _Complex);
    s += creal(z) * 10 + cimag(z);
  }
  va_end(ap);
  return s;
}

int main(void) {
  pd("gz", gz);
  pf("gf", gf);
  for (int i = 0; i < 3; i++) pd("garr", garr[i]);
  printf("gp.c %d\n", gp.c);
  pd("gp.z", gp.z);
  pf("gp.w", gp.w);
  pd("gprod", gprod);
  pd("gquot", gquot);
  pd("gneg", gneg);
  printf("sizes %zu %zu %zu\n", sizeof(float _Complex), sizeof(double _Complex), sizeof gp);

  volatile double x = 2.0;
  double _Complex z = CMPLX(3.0, 4.0), w;
  /* Mixed operations: the real operand takes part as a real value. */
  pd("x+z", x + z);
  pd("z+x", z + x);
  pd("x-z", x - z);
  pd("z-x", z - x);
  pd("x*z", x * z);
  pd("z*x", z * x);
  pd("z/x", z / x);
  pd("x/z", 25.0 / z);
  pd("z*z", z * z);
  pd("z/z", z / z);
  pd("-z", -z);
  /* The imaginary part of x - z for z with a +0 imaginary part is -0. */
  w = CMPLX(1.0, 0.0);
  pd("x-w", x - w);
  printf("signbit %d\n", signbit(cimag(x - w)) != 0);
  /* An infinite part times a real: no NaN from 0 * inf in the other part. */
  w = CMPLX(3.0, INFINITY);
  pd("x*w", x * w);
  double y = 2.0;
  y *= w;
  printf("y %a\n", y);
  int i = 2;
  i *= z;
  printf("i %d\n", i);
  /* Conversions. */
  int k = z;
  _Bool b0 = CMPLX(0.0, -0.0), b1 = CMPLX(0.0, 1.0), b2 = CMPLX(NAN, 0.0);
  printf("k %d bools %d %d %d\n", k, b0, b1, b2);
  float _Complex fz = z;
  pf("fz", fz);
  double _Complex back = fz;
  pd("back", back);
  pd("from int", (double _Complex)7);
  pd("from float", 1.5f);
  /* Comparisons. */
  printf("eq %d %d %d %d\n", z == CMPLX(3.0, 4.0), z == 3.0, CMPLX(3.0, 0.0) == 3, z != z);
  printf("negzero eq %d\n", CMPLX(0.0, -0.0) == 0);
  printf("nan eq %d\n", CMPLX(NAN, 0.0) == CMPLX(NAN, 0.0));
  /* Parts. */
  double *pr = &__real__ z, *pi = &__imag__ z;
  *pr = 5.0;
  *pi += 1.0;
  pd("parts", z);
  __real__ z = -1.0;
  __imag__ z *= 2;
  pd("parts2", z);
  printf("real of real %a, imag of real %a\n", __real__ x, __imag__ x);
  printf("creal/cimag %a %a\n", creal(z), cimag(z));
  /* Compound assignment. */
  z = CMPLX(1.0, 1.0);
  z += 1.0;
  pd("+=", z);
  z -= CMPLX(0.0, 3.0);
  pd("-=", z);
  z *= 2;
  pd("*=", z);
  z /= 4.0;
  pd("/=", z);
  z *= CMPLX(0.0, 1.0);
  pd("*= i", z);
  /* Conditions. */
  if (CMPLX(0.0, 1.0)) printf("true\n");
  if (!CMPLX(0.0, 0.0)) printf("not\n");
  printf("and %d or %d cond %d\n", CMPLX(0.0, 2.0) && 1, CMPLX(0.0, 0.0) || 0,
         CMPLX(0.0, 0.0) ? 1 : 2);
  pd("cond", x > 1 ? z : 1.0);
  /* Calls. */
  pd("twice", twice(CMPLX(1.25, -2.0)));
  pf("swapf", swapf(CMPLXF(1.0f, 2.0f)));
  printf("sum %a\n", sum(3, CMPLX(1.0, 2.0), CMPLX(3.0, 4.0), (double _Complex)5.0));
  /* An imaginary constant and I. */
  pd("2i", __extension__ 2.0i);
  pf("I", I);
  pd("1+I", 1 + I);
  return (int)creal(gz) + 1;
}
