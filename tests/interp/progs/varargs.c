/* Variadic functions: va_start, va_arg, va_end, va_copy, va_list to a helper. */
#include <stdio.h>
#include <stdarg.h>
static int sum(int n, ...) {
  va_list ap; va_start(ap, n);
  int s = 0; for (int i = 0; i < n; i++) s += va_arg(ap, int);
  va_end(ap); return s;
}
static double mixed(const char *fmt, ...) {
  va_list ap; va_start(ap, fmt); double t = 0;
  for (const char *p = fmt; *p; p++) {
    switch (*p) {
    case 'i': t += va_arg(ap, int); break;
    case 'l': t += (double)va_arg(ap, long); break;
    case 'd': t += va_arg(ap, double); break;
    case 's': t += (double)va_arg(ap, char *)[0]; break;
    }
  }
  va_end(ap); return t;
}
static int vsum(int n, va_list ap) { int s = 0; while (n--) s += va_arg(ap, int); return s; }
static int twice(int n, ...) {
  va_list ap, aq; va_start(ap, n); va_copy(aq, ap);
  int a = vsum(n, ap); int b = vsum(n, aq);
  va_end(aq); va_end(ap); return a * 1000 + b;
}
struct big { int a[5]; };
static int structs(int n, ...) {
  va_list ap; va_start(ap, n); int s = 0;
  for (int i = 0; i < n; i++) { struct big b = va_arg(ap, struct big); s += b.a[0] + b.a[4]; }
  va_end(ap); return s;
}
int main(void) {
  printf("%d %d\n", sum(0), sum(5, 1, 2, 3, 4, 5));
  printf("%g\n", mixed("ilds", 1, 2L, 0.5, "A"));
  printf("%d\n", twice(3, 10, 20, 30));
  struct big x = {{1, 0, 0, 0, 2}}, y = {{10, 0, 0, 0, 20}};
  printf("%d\n", structs(2, x, y));
  char c = 'z'; short sh = -4; float f = 1.5f;
  printf("%c %d %f\n", c, sh, f);
  return 0;
}
