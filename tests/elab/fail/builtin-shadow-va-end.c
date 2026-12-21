/* expect: conv.pointer-to-int */
/* A local of the name of the builtin that <stdarg.h>'s va_end expands to
   hides it (#477), as in GCC 14. */
#include <stdarg.h>
int f(int n, ...) {
  va_list ap;
  int (*__builtin_va_end)(int) = 0;
  va_start(ap, n);
  int x = va_arg(ap, int);
  va_end(ap);
  return x;
}
