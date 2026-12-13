/* expect-ub: pointer-compare */
#include <stdio.h>
int main(void) { int a = 1, b = 2; int *p = &a, *q = &b; printf("%d\n", p < q); return 0; }
