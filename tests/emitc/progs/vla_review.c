/* Variably modified types: bounds from parameter typeof specifiers,
   _Alignas type names (not evaluated), typeof operands (evaluated), va_arg
   and compound literals of pointers to variable length arrays, updates
   through other lvalues than names, static pointers to variable length
   arrays, old-style parameters, and statement expressions whose result type
   has bounds of their own. */
#include <stdarg.h>
#include <stdio.h>

static int spec(int n, __typeof__(int (*)[n]) p) { return (int)sizeof *p; }

static int alignas_bound(void) {
  int n = 1;
  _Alignas(int[++n]) int x = 0;
  return n + x;
}

static int typeof_operand(void) {
  int n = 2;
  int a[n][n];
  int i = 0;
  __typeof__(a[i++]) b;
  b[0] = 0;
  return i + b[0];
}

static int va(int n, ...) {
  va_list ap;
  va_start(ap, n);
  int (*p)[n] = va_arg(ap, int (*)[n]);
  int r = (*p)[1] + (int)sizeof *va_arg(ap, int (*)[n + 1]);
  va_end(ap);
  return r;
}

static int literal(int n) {
  int a[2] = {3, 4};
  return (*(int (*)[n]){&a})[1];
}

static int update(int n) {
  int b[3][n];
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < n; j++) b[i][j] = i * 10 + j;
  int (*p[2])[n] = {b, b};
  p[0]++;
  ++p[1];
  p[1] += 1;
  int (*volatile v)[n] = b;
  v++;
  int (*old)[n] = p[0]--;
  return (*old)[1] * 1000 + (*p[0])[1] * 100 + (*p[1])[0] * 10 + (*v)[0] / 10;
}

static int g[3][4];
static int statics(int n, int first) {
  static int (*p)[n];
  static int (*q[2])[n + 1] = {0, 0};
  if (first) {
    p = (int (*)[n])g;
    q[1] = (int (*)[n + 1])g;
  } else
    p++;
  return (int)(sizeof *p + sizeof *q[1]) * 100 + (int)(p - (int (*)[n])g);
}

/* (The bound is evaluated on entry, 6.9.1p10; GCC 15 reads n again at the
   sizeof, so n is not assigned here.) */
int kr(n, p, m) int n; int (*p)[n + 1]; int m; {
  return (int)sizeof *p * 10 + (*p)[m];
}
int kr2(p, n) int n; int (*p)[n]; { return (int)sizeof *p; }

static int stmt_expr(void) {
  int a[2][2] = {{1, 2}, {3, 4}};
  int r = ({ int n = 2; (int (*)[n])a; })[1][0];
  int s = (int)sizeof *({ int m = 3; int (*q)[m] = 0; q; });
  return r * 100 + s;
}

int main(void) {
  int a[3] = {1, 2, 3};
  int c[3];
  int v[2] = {5, 6};
  int r1 = spec(3, &a);
  int r2 = alignas_bound();
  int r3 = typeof_operand();
  printf("%d %d %d\n", r1, r2, r3);
  int r4 = va(2, &v, &c);
  int r5 = literal(2);
  int r6 = update(2);
  printf("%d %d %d\n", r4, r5, r6);
  int r7 = statics(4, 1);
  int r8 = statics(4, 0);
  printf("%d %d\n", r7, r8);
  int r9 = kr(2, &a, 2);
  int r10 = kr2(&a, 3);
  printf("%d %d %d\n", r9, r10, stmt_expr());
  return 0;
}
