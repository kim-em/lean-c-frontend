/* Outermost parameter bounds that --emit=c cannot print in the declarator
   (#189 review): their bounds stay in the body, under the naming that the
   elaborator reads back as the link (Param.outerBound), so that every
   evaluation on entry happens once and in order. */
#include <stdio.h>

static char trace[16];
static int ntrace;
static int step(int d) { trace[ntrace++] = (char)('0' + d); return 1; }

/* Type names with bounds in the size: their evaluations are kept. */
static int nested(int n, int m, void *p,
                  int a[sizeof (__typeof__ (*(int (*)[n++])p)[m++])]) {
  return n * 10 + m + (a != 0);
}
static int names(int n, int m, int a[sizeof (int (*[n++])[m++])]) {
  return n * 10 + m + (a != 0);
}
/* An earlier entry evaluation that stays in the body comes first. */
static int order(int n, int (*p)[n], __typeof__ (p[step(1)]) a, int b[step(2)]) {
  return (a != 0) + (b != 0);
}
/* The fresh bound of a typeof operand's type name is a's own. */
static int typed(int n, void *p, __typeof__ (*(int (*)[n++])p) a) { return a[0] + n; }
/* An old-style definition's variable bound. */
static int knr(n, a) int n; int a[n]; { return a[n - 1]; }

int main(void) {
  int x[8] = {1, 2, 3, 4, 5, 6, 7, 8};
  int r = order(2, (int (*)[2])x, (int *)x, x);
  printf("%d %d %d %s\n", nested(1, 2, x, x), names(1, 2, x), r, trace);
  printf("%d %d\n", typed(2, x, x), knr(3, x));
  return 0;
}
