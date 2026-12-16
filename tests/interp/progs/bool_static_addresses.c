/* Static pointer initialisers (issue #68 follow-ups): a dead arm naming
   a parameter, a lifted static an inline definition's static refers to
   through its initialiser, and a symbol a later declaration makes weak. */
#include <stdio.h>
int g, h;
static int pick(int *p) {
  static _Bool b = (_Bool)(1 ? &g : p);
  static int *q = 0 ? p : &h;
  static long l = (long)(1 ? &g : p);
  return b + (q == &h) + (l == (long)&g);
}
inline int inl(void) { static const int a = 3; static const _Bool c = (_Bool)&a; return c; }
extern int w;
_Bool bw = (_Bool)&w;
extern int w __attribute__((weak));
int main(void) {
  printf("%d %d\n", pick(0), bw);
  return 0;
}
