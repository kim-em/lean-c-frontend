/* expect-ub: va-arg */
/* va_arg(ap, float *) consumes an argument passed as int *: pointers to
   incompatible types (C11 7.16.1.1p2). */
#include <stdarg.h>
static float first(int n, ...) {
  va_list ap;
  va_start(ap, n);
  float *p = va_arg(ap, float *);
  va_end(ap);
  return p ? 1.0f : 0.0f;
}
int main(void) {
  int x = 1;
  return (int)first(1, &x);
}
