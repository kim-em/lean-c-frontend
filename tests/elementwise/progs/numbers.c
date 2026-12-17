/* Clang's elementwise minimum and maximum builtins on numbers: signed
   zeros, infinities, subnormals, equal and ordered operands, in float and
   double, on volatile operands and on constants. The results are IEEE
   754-2019's, and the bundled Clang agrees. */
#include <stdio.h>
#include <string.h>

static unsigned long long d2u(double d) { unsigned long long u; memcpy(&u, &d, sizeof u); return u; }
static unsigned f2u(float f) { unsigned u; memcpy(&u, &f, sizeof u); return u; }
static double u2d(unsigned long long u) { double d; memcpy(&d, &u, sizeof d); return d; }
static float u2f(unsigned u) { float f; memcpy(&f, &u, sizeof f); return f; }

static const unsigned long long dops[] = {
  0x0000000000000000ull, 0x8000000000000000ull, 0x3ff0000000000000ull, 0xbff0000000000000ull,
  0x4000000000000000ull, 0x7ff0000000000000ull, 0xfff0000000000000ull, 0x0000000000000001ull,
  0x8000000000000001ull, 0x7fefffffffffffffull, 0x000fffffffffffffull,
};
static const unsigned fops[] = {
  0x00000000u, 0x80000000u, 0x3f800000u, 0xbf800000u, 0x40000000u, 0x7f800000u, 0xff800000u,
  0x00000001u, 0x80000001u, 0x7f7fffffu, 0x007fffffu,
};

int main(void) {
  unsigned long long h = 0;
  for (int i = 0; i < 11; i++)
    for (int j = 0; j < 11; j++) {
      volatile double a = u2d(dops[i]), b = u2d(dops[j]);
      volatile float x = u2f(fops[i]), y = u2f(fops[j]);
      unsigned long long r[4];
      unsigned s[4];
      r[0] = d2u(__builtin_elementwise_minimum(a, b));
      r[1] = d2u(__builtin_elementwise_maximum(a, b));
      r[2] = d2u(__builtin_elementwise_minimumnum(a, b));
      r[3] = d2u(__builtin_elementwise_maximumnum(a, b));
      s[0] = f2u(__builtin_elementwise_minimum(x, y));
      s[1] = f2u(__builtin_elementwise_maximum(x, y));
      s[2] = f2u(__builtin_elementwise_minimumnum(x, y));
      s[3] = f2u(__builtin_elementwise_maximumnum(x, y));
      for (int k = 0; k < 4; k++) h = h * 1000003u + r[k] + s[k];
      if (i < 3 && j < 3)
        printf("%d %d: %llx %llx %llx %llx / %x %x %x %x\n", i, j, r[0], r[1], r[2], r[3],
               s[0], s[1], s[2], s[3]);
    }
  printf("hash %llx\n", h);
  /* Constants, and the type of the result. */
  unsigned long long c1 = d2u(__builtin_elementwise_minimum(0.0, -0.0));
  unsigned long long c2 = d2u(__builtin_elementwise_maximum(-0.0, 0.0));
  unsigned long long c3 = d2u(__builtin_elementwise_minimumnum(-0.0, 0.0));
  unsigned long long c4 = d2u(__builtin_elementwise_maximumnum(0.0, -0.0));
  printf("%llx %llx %llx %llx\n", c1, c2, c3, c4);
  unsigned c5 = f2u(__builtin_elementwise_minimum(-0.0f, 0.0f));
  unsigned c6 = f2u(__builtin_elementwise_maximumnum(1.5f, -2.5f));
  printf("%x %x %d %d\n", c5, c6, (int)sizeof(__builtin_elementwise_minimum(1.0f, 2.0f)),
         (int)sizeof(__builtin_elementwise_maximum(1.0, 2.0)));
  const double cd = 3.0;
  float f = 0.25f;
  double g1 = __builtin_elementwise_maximumnum(cd, cd + 1);
  double g2 = __builtin_elementwise_minimum(f, f * 2);
  printf("%g %g\n", g1, g2);
  return 0;
}
