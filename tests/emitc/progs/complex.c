/* Complex values through --emit=c: constants with infinite, NaN and
   negative-zero parts, folded products in function bodies, parts as
   lvalues, conversions in both directions, and complex members and arrays
   in static data. */
#include <complex.h>
#include <math.h>
#include <stdio.h>
#include <string.h>

struct rec { float _Complex f; double _Complex d[2]; short tail; };
static struct rec r = {CMPLXF(1.0f, -2.0f), {CMPLX(INFINITY, -0.0), CMPLX(0.5, 0.25)}, 9};
double _Complex specials[] = {CMPLX(NAN, 1.0), CMPLX(-INFINITY, INFINITY), __extension__ -0.0i};
static const float _Complex fc = (2.0f + 3.0f * I) * (1.0f - 1.0f * I);

static void show(const char *s, double _Complex z) {
  double re = creal(z), im = cimag(z);
  printf("%s %s%a %s%a\n", s, isnan(re) ? "nan" : signbit(re) ? "-" : "+", isnan(re) ? 0.0 : __builtin_fabs(re),
         isnan(im) ? "nan" : signbit(im) ? "-" : "+", isnan(im) ? 0.0 : __builtin_fabs(im));
}

int main(void) {
  show("r.f", r.f);
  show("r.d0", r.d[0]);
  show("r.d1", r.d[1]);
  printf("tail %d\n", r.tail);
  for (unsigned i = 0; i < 3; i++) show("special", specials[i]);
  show("fc", fc);
  /* Folded in the body: finite constant operands and result. */
  double _Complex p = (1.0 + 2.0 * I) * (3.0 + 4.0 * I);
  double _Complex q = (1.0 + 2.0 * I) / (3.0 + 4.0 * I);
  show("p", p);
  show("q", q);
  double _Complex z = 0;
  __real__ z = 1.5;
  __imag__ z = -2.5;
  show("z", z);
  float _Complex fz = (float _Complex)z;
  show("fz", fz);
  long l = (long)z;
  unsigned char bytes[sizeof z];
  memcpy(bytes, &z, sizeof z);
  printf("l %ld first byte %d last byte %d\n", l, bytes[0], bytes[15]);
  return (int)cimag(r.d[1] * 8);
}
