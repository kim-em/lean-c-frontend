/* Variadic functions defined here and called from main.c, one forwarding
   its va_list to a function of main.c, and one taking a va_list copy. */
#include <stdarg.h>
int vsum(int n, va_list ap);
int sum(int n, ...) {
  va_list ap;
  va_start(ap, n);
  int s = vsum(n, ap);
  va_end(ap);
  return s;
}
double mean(int n, ...) {
  va_list ap, again;
  va_start(ap, n);
  va_copy(again, ap);
  double s = 0;
  for (int i = 0; i < n; i++) s += va_arg(ap, double);
  double first = n > 0 ? va_arg(again, double) : 0;
  va_end(again);
  va_end(ap);
  /* The first argument again, read through the copy. */
  return n ? s / n + 100 * first : 0;
}
