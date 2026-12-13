/* expect-ub: pointer-arithmetic */
#include <stdio.h>
int main(void) { int a[4] = {0}; int *p = a + 6; p -= 4; printf("%d\n", *p); return 0; }
