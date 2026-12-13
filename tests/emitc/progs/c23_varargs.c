/* lean-cfront: -std=gnu23 */
/* C23 variadic functions without named parameters: va_start(ap). */
#include <stdarg.h>
#include <stdio.h>
static int sum(...) {
  va_list ap;
  va_start(ap);
  int n = va_arg(ap, int), s = 0;
  for (int i = 0; i < n; i++) s += va_arg(ap, int);
  va_end(ap);
  return s;
}
int main(void) {
  printf("%d\n", sum(3, 1, 2, 3));
  return sum(2, 4, 5);
}
