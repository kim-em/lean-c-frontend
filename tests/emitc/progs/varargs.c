/* Variadic functions with va_list, va_copy and va_list parameters. */
#include <stdio.h>
#include <stdarg.h>
int vsum(int n, va_list ap) { int s = 0; while (n--) s += va_arg(ap, int); return s; }
int sum(int n, ...) {
  va_list ap, cp;
  va_start(ap, n);
  va_copy(cp, ap);
  int a = vsum(n, ap);
  int b = 0;
  for (int i = 0; i < n; i++) b += va_arg(cp, int);
  va_end(cp);
  va_end(ap);
  return a * 1000 + b;
}
double mixed(const char *fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  double r = 0;
  for (const char *p = fmt; *p; p++) {
    if (*p == 'i') r += va_arg(ap, int);
    else if (*p == 'd') r += va_arg(ap, double);
    else if (*p == 'l') r += va_arg(ap, long);
    else if (*p == 's') r += *va_arg(ap, const char *);
  }
  va_end(ap);
  return r;
}
int my_printf(const char *fmt, ...) {
  va_list ap; va_start(ap, fmt); int r = vprintf(fmt, ap); va_end(ap); return r;
}
int main(void) {
  float f = 2.5f; char c = 3; short sh = 4;
  printf("%d\n", sum(4, 1, 2, 3, c));
  printf("%g\n", mixed("idls", 1, f, 100L, (const char *)"A"));
  my_printf("%s-%d-%g\n", "x", sh, f);
  return sum(2, 5, 6) % 100;
}
