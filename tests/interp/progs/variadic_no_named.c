/* needs-gcc: 14 emitc-needs-gcc: 14 */
/* A variadic function without a named parameter, a GNU extension before
   C23 (#389): its arguments are read with va_arg, after
   __builtin_va_start(ap, 0), which GCC 14 accepts silently. */
#include <stdarg.h>
#include <stdio.h>
int sum(...) {
  va_list ap;
  __builtin_va_start(ap, 0);
  int n = va_arg(ap, int), s = 0;
  for (int i = 0; i < n; i++) s += va_arg(ap, int);
  va_end(ap);
  return s;
}
int main(void) {
  printf("%d %d\n", sum(3, 1, 2, 3), sum(0));
  return 0;
}
