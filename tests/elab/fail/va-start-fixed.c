/* expect: expr.va-start */
#include <stdarg.h>
void f(int n) { va_list ap; va_start(ap, n); va_end(ap); }
