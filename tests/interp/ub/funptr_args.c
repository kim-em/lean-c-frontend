/* expect-ub: incompatible-call */
#include <stdio.h>
static double half(double x) { return x / 2; }
int main(void) {
  int (*f)(int) = (int (*)(int))half;
  printf("%d\n", f(4));
  return 0;
}
