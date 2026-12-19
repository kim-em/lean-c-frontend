/* A function alloca of a type GCC does not take as its builtin's is an
   ordinary function in the GNU dialects too, defined and called, at every
   optimisation level, as in GCC (#365). */
#include <stdio.h>

int alloca(int n) { return n * 3 + 1; }

int main(void) {
  int t = 0;
  for (int i = 0; i < 4; i++) t += alloca(i);
  int (*fp)(int) = alloca;
  printf("%d %d\n", t, fp(10) + (&alloca)(1));
  return 0;
}
