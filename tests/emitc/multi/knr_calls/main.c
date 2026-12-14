#include <stdio.h>
/* A prototype for widen, compatible with its K&R definition's promoted
   types, and declarations without prototypes for the others. */
int widen(int, int, double);
long scale();
double half();
int nothing();
int main(void) {
  int v = 21;
  const int *pv = &v;
  char c = 'A';
  printf("%d %ld %g %g %d\n", widen(c, (short)300, 1.25), scale(pv, 2L), half(5.0), half((double)3), nothing());
  return 0;
}
