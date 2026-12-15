/* long double values through calls: parameters, returns, variadic
   arguments (va_arg), structures, pointers and unions. */
#include <stdarg.h>
#include <stdio.h>
#include "bits.h"
struct P { long double a, b; };
long double sum(int n, ...) {
  va_list ap;
  va_start(ap, n);
  long double s = 0;
  for (int i = 0; i < n; i++) s += va_arg(ap, long double);
  va_end(ap);
  return s;
}
struct P swap(struct P p) { struct P q = { p.b, p.a }; return q; }
long double fma3(long double x, long double y, long double z) { return x * y + z; }
static long double sq(long double x) { return x * x; }
int main(void) {
  pbits(sum(3, 1.0L, 0.1L, -2.5L));
  struct P p = { 1.0L / 7, 2.0L / 7 };
  struct P q = swap(p);
  pbits(q.a); pbits(q.b);
  pbits(fma3(1.0L / 3, 3.0L, -1.0L));
  long double arr[3] = { 1, 2, 3 }, *pp = arr;
  *pp++ += 0.5L;
  pbits(arr[0] + *pp);
  long double (*fp)(long double) = sq;
  pbits(fp(1.1L));
  union { long double ld; double d[2]; } un = { .ld = -1.0L };
  pbits(un.ld);
  long double m = 2;
  m = m > 1 ? m * m : -m;
  pbits(m);
  pbits(__builtin_infl()); pbits(__builtin_huge_vall()); pbits(-__builtin_infl());
  return 0;
}
