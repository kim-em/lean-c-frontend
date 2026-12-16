/* needs-gcc: 12 */
/* Complex multiplication and division as GCC computes them at -O0
   (docs/INTERP.md, Complex multiplication and division): every
   combination of zeros, ones, infinities and NaNs in each part, values at
   the ends of the range (the scaling of double division, and the
   alternative formula when the ratio underflows), and pseudo-random
   operands, whose results show the rounding of each step. GCC 11
   divides without the scaling, so the program needs GCC 12 or later. */
#include <complex.h>
#include <float.h>
#include <math.h>
#include <stdio.h>

static void part(double v) {
  if (isnan(v)) printf(" nan"); else printf(" %a", v);
}
static void pd(double _Complex z) { part(creal(z)); part(cimag(z)); printf("\n"); }

static const double special[] = {0.0, -0.0, 1.0, -1.0, INFINITY, -INFINITY, NAN, 3.0};
#define NS (sizeof special / sizeof special[0])

static unsigned long long rng = 88172645463325252ull;
static unsigned long long next(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
static double pick(void) {
  /* A ratio of small integers, sometimes scaled far up or down. */
  double n = (double)(long long)(next() % 2000001) - 1000000;
  double v = n / (double)(next() % 1000 + 1);
  switch (next() % 8) {
    case 0: return v * 0x1p1000;
    case 1: return v * 0x1p-1040;
    case 2: return v * 0x1p-500;
    default: return v;
  }
}

int main(void) {
  /* Special values, both formats. */
  for (unsigned a = 0; a < NS; a++)
    for (unsigned b = 0; b < NS; b++)
      for (unsigned c = 0; c < NS; c++)
        for (unsigned d = 0; d < NS; d++) {
          if ((a * 7 + b * 5 + c * 3 + d) % 3 != 0) continue;
          volatile double _Complex z = CMPLX(special[a], special[b]);
          volatile double _Complex w = CMPLX(special[c], special[d]);
          volatile float _Complex zf = CMPLXF(special[a], special[b]);
          volatile float _Complex wf = CMPLXF(special[c], special[d]);
          printf("%u%u%u%u *", a, b, c, d); pd(z * w);
          printf("%u%u%u%u /", a, b, c, d); pd(z / w);
          printf("%u%u%u%u f*", a, b, c, d); pd(zf * wf);
          printf("%u%u%u%u f/", a, b, c, d); pd(zf / wf);
          volatile double x = special[a];
          printf("%u%u%u%u r/", a, b, c, d); pd(x / w);
        }
  /* The ends of the range. */
  static const double edge[] = {DBL_MAX, -DBL_MAX, DBL_MAX / 3, DBL_MIN, 0x1p-1074, -0x1p-1060,
                                0x1p-60, 0x1p600, 1.0, 0x1.8p-1023};
  for (unsigned i = 0; i < sizeof edge / sizeof edge[0]; i++)
    for (unsigned j = 0; j < sizeof edge / sizeof edge[0]; j++) {
      volatile double _Complex z = CMPLX(edge[i], edge[j]);
      volatile double _Complex w = CMPLX(edge[j], edge[(i + j) % 10]);
      printf("edge %u %u *", i, j); pd(z * w);
      printf("edge %u %u /", i, j); pd(z / w);
      volatile float _Complex zf = CMPLXF((float)(edge[i] * 0x1p-900), 1.0f);
      volatile float _Complex wf = CMPLXF(FLT_MAX, (float)edge[j]);
      printf("edgef %u %u /", i, j); pd(zf / wf);
    }
  /* Three boundaries of double division (#145): Smith's ordinary formula
     only when |r| > DBL_MIN; the scale-up condition; and the scaling
     testing the divisor part Smith's branch picks (a NaN c). */
  static const double bnd[][4] = {
    {0.0, DBL_MAX, 0x1p-1074, DBL_EPSILON},
    {DBL_MIN, DBL_MIN, 0.5, 0x1.0000000000001p-2},
    {0x1p-1074, 0x1p-52, NAN, INFINITY}};
  for (unsigned i = 0; i < sizeof bnd / sizeof bnd[0]; i++) {
    volatile double _Complex z = CMPLX(bnd[i][0], bnd[i][1]);
    volatile double _Complex w = CMPLX(bnd[i][2], bnd[i][3]);
    printf("boundary %u /", i); pd(z / w);
  }
  /* Pseudo-random operands. */
  for (int i = 0; i < 300; i++) {
    /* One call per statement: the order of the picks is fixed. */
    double v[8];
    for (int k = 0; k < 8; k++) v[k] = pick();
    volatile double _Complex z = CMPLX(v[0], v[1]);
    volatile double _Complex w = CMPLX(v[2], v[3]);
    volatile float _Complex zf = CMPLXF((float)v[4], (float)v[5]);
    volatile float _Complex wf = CMPLXF((float)v[6], (float)v[7]);
    printf("rand %d *", i); pd(z * w);
    printf("rand %d /", i); pd(z / w);
    printf("rand %d f*", i); pd(zf * wf);
    printf("rand %d f/", i); pd(zf / wf);
  }
  return 0;
}
