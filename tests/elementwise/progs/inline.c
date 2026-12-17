/* The builtins in inline definitions with external linkage (C99 `inline`
   and `extern inline` with gnu_inline), which may not refer to an
   identifier with internal linkage (C11 6.7.4p3): --emit=c's helpers have
   external linkage, are always inlined and define no symbol. */
#include <stdio.h>
#include <string.h>
inline double lo(double a, double b) { return __builtin_elementwise_minimum(a, b); }
extern double lo(double, double);
extern inline __attribute__((gnu_inline)) float hi(float a, float b) { return __builtin_elementwise_maximumnum(a, b); }
float hi(float a, float b) { return __builtin_elementwise_maximumnum(b, a); }
static inline double mid(double a, double b) { return __builtin_elementwise_maximum(a, b); }
static unsigned long long bits(double d) { unsigned long long u; memcpy(&u, &d, sizeof u); return u; }
int main(void) {
  volatile double z = 0.0, nz = -0.0;
  volatile float one = 1.0f;
  printf("%llx %llx %g\n", bits(lo(z, nz)), bits(mid(nz, z)), (double)hi(one, __builtin_nanf("")));
  return 0;
}
