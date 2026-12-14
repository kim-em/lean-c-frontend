#include <stdarg.h>
#include <stdio.h>
int sum(int, ...);
double mean(int, ...);
int vsum(int n, va_list ap) {
  int s = 0;
  for (int i = 0; i < n; i++) s += va_arg(ap, int);
  return s;
}
static void report(const char *fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  vprintf(fmt, ap);
  va_end(ap);
}
int main(void) {
  char c = 3;
  short s = 4;
  report("%d %d %g %s\n", sum(4, 1, 2, c, s), sum(0), mean(3, 1.0, 2.5, (double)3.5f), "done");
  return 0;
}
