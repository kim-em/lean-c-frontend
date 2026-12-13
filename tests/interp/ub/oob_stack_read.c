/* expect-ub: out-of-bounds */
#include <stdio.h>
int main(void) { int a[4] = {1, 2, 3, 4}; int *p = a + 4; printf("%d\n", *p); return 0; }
