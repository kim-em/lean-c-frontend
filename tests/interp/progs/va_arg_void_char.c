/* va_arg may take a pointer to void for a pointer to a character type and
   the reverse (C11 7.16.1.1p2). */
#include <stdarg.h>
#include <stdio.h>
static void show(int n, ...) {
  va_list ap;
  va_start(ap, n);
  const char *s = va_arg(ap, const char *);
  void *v = va_arg(ap, void *);
  unsigned u = va_arg(ap, unsigned);
  va_end(ap);
  printf("%s %s %u\n", s, (char *)v, u);
}
int main(void) {
  char buf[] = "two";
  show(3, (void *)"one", buf, 3);
  return 0;
}
