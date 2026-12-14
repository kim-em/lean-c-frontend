/* expect-floating: forced */
/* Fetching a variadic double is not a conversion: a signalling NaN passed
   and fetched unchanged is no floating operation. */
#include <stdarg.h>
#include <string.h>
static int same(int n, ...) {
  va_list ap;
  va_start(ap, n);
  double d = va_arg(ap, double);
  va_end(ap);
  return d == d;
}
int main(void) {
  unsigned long long u = 0x7ff0000000000001ULL;
  double x;
  memcpy(&x, &u, sizeof x);
  return same(1, x);
}
