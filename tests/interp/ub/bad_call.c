/* expect-ub: incompatible-call */
#include <stdio.h>
static int twice(int x) { return 2 * x; }
int main(void) { double (*f)(double) = (double (*)(double))twice; printf("%f\n", f(2.0)); return 0; }
