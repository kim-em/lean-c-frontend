/* expect-ub: out-of-bounds */
#include <stdio.h>
int main(void) { int a[4]; int *p = a; for (int i = 0; i <= 4; i++) p[i] = i; printf("%d\n", a[0]); return 0; }
