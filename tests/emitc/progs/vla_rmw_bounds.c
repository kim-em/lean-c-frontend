/* `++`, `--`, `+=` and `-=` on pointers to variable length arrays
   (`vmPtrIncDec`, `vmPtrCompoundAssign`, #142) on named objects and other
   lvalues, and the bounds of type names in expressions (`vlaBoundExpr`,
   #161): sizeof, casts, compound literals, va_arg, nested and with side
   effects. */
#include <stdarg.h>
#include <stdio.h>

static int calls;
static int next(int k) { calls++; return k; }

static int va(int n, ...) {
  va_list ap;
  va_start(ap, n);
  int (*p)[n] = va_arg(ap, int (*)[n + 0]);
  va_end(ap);
  return p[1][0];
}

int main(void) {
  int n = 3, m = 2;
  int a[6][3];
  for (int i = 0; i < 6; i++)
    for (int j = 0; j < 3; j++) a[i][j] = i * 10 + j;
  int (*p)[n] = a;
  int s = 0;
  s += (*p++)[0];
  s += (*++p)[1];
  s += (*p--)[2];
  s += (*--p)[0];
  p += 3;
  p -= m;
  s += p[0][0] * 100;
  int (*ps[2])[n] = { a, a + 1 };
  int k = 0;
  ps[k++]++;
  ps[k--] += 2;
  --ps[next(0)];
  ps[next(1)] -= 1;
  int (**pp)[n] = &ps[1];
  (*pp)++;
  *pp += next(1);
  s += (int)(ps[0] - a) * 1000 + (int)(ps[1] - a) * 10000;
  int i = 2;
  unsigned long z = sizeof (int[i++][next(m)]);
  s += (int)z + i * 1000000;
  int (*q)[n] = (int (*)[n + next(0)])a;
  int (*r)[n] = (int (*)[n]){ a + 1 };
  s += q[1][1] + r[0][2] + (int)sizeof *(int (*)[next(n) + 1])a;
  s += (int)sizeof (int (*)[n++]);
  s += va(3, a);
  printf("%d %d %d\n", s, calls, n);
  return 0;
}
