/* expect: expr.va-arg-type */
/* va_arg of a variable length array type: undefined (C11 7.16.1.1p2: no
   pointer type is spelled by appending '*' to it); GCC 11 to 15 stop with
   an internal compiler error. */
#include <stdarg.h>
int f(int n, ...) {
  va_list ap;
  va_start(ap, n);
  int *p = va_arg(ap, int[n]);
  va_end(ap);
  return *p;
}
