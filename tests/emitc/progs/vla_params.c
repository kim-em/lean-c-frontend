/* Variably modified parameters through --emit=c: bounds saved on entry
   (also when a later declarator changes what they read, or has side
   effects), bounds of earlier parameters in later declarators, a
   variadic function whose last parameter is variably modified, and a
   bound that is a comma expression. */
#include <stdarg.h>
#include <stdio.h>

static int calls;
static int g(int x) { calls++; return x; }

static size_t two(int n, int (*p)[n], int (*q)[++n]) {
  return sizeof *p + sizeof *q + (size_t)n;
}

static size_t later(int n, int (*p)[n], int (*q)[sizeof *p]) {
  return sizeof *q / sizeof(int);
}

static int side(int n, int (*a)[g(n + 1)]) {
  int s = 0;
  for (int j = 0; j < n + 1; j++) s += a[1][j];
  return s + (int)(sizeof *a / sizeof(int));
}

static int var(int n, int (*p)[n], ...) {
  va_list ap;
  va_start(ap, p);
  int x = va_arg(ap, int);
  va_end(ap);
  return x + (int)(sizeof *p / sizeof(int));
}

int main(void) {
  int a2[1][2] = {{1, 2}};
  int a3[1][3] = {{3, 4, 5}};
  printf("%zu\n", two(2, a2, a3));
  int b[1][8];
  printf("%zu\n", later(2, a2, b));
  int c[2][3] = {{1, 2, 3}, {4, 5, 6}};
  int sc = side(2, c);
  printf("%d %d\n", sc, calls);
  printf("%d\n", var(2, a2, 40));
  int i = 0, n = 2;
  int m[3][2] = {{1, 2}, {3, 4}, {5, 6}};
  int (*r)[(++i, n)] = m;
  printf("%d %d\n", r[1][0], i);
  return 0;
}
