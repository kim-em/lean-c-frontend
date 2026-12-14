/* expect: unsupported.va-arg-array */
/* va_arg of an array type: undefined (C11 7.16.1.1p2); GCC reads it as an
   aggregate passed by value, which no argument can be. */
#include <stdarg.h>
int f(int n, ...) {
  va_list ap;
  va_start(ap, n);
  int *p = va_arg(ap, int[3]);
  va_end(ap);
  return *p;
}
