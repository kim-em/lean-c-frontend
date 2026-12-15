/* long double through calls: parameters, returns, variadic arguments,
   function pointers, and the classification macros of <math.h>. */
#include <math.h>
#include <stdarg.h>
#include <stdio.h>
static long double sum(int n, ...) {
  va_list ap;
  va_start(ap, n);
  long double t = 0;
  for (int i = 0; i < n; i++) t += va_arg(ap, long double);
  va_end(ap);
  return t;
}
static long double twice(long double x) { return 2 * x; }
int main(void) {
  long double (*fp)(long double) = twice;
  long double t = sum(3, 1.0L, 0.5L, (long double)0.25f);
  long double inf = __builtin_infl(), h = __builtin_huge_vall(), n = __builtin_nanl("");
  printf("%a %a\n", (double)t, (double)fp(t));
  printf("%d %d %d %d\n", isnan(n), isinf(inf), inf == h, isfinite(t));
  printf("%d %d %d\n", fpclassify(t) == FP_NORMAL, signbit(-t) != 0, isless(t, inf));
  printf("%d %d %d %d\n", (int)sizeof(__builtin_inf()), (int)sizeof(__builtin_inff()),
         (int)sizeof(__builtin_infl()), (int)sizeof(__builtin_nanl("")));
  return 0;
}
