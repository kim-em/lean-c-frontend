/* expect-ub: pointer-subtract */
#include <stdio.h>
int main(void) { int a[2], b[2]; long d = &a[0] - &b[0]; printf("%ld\n", d); return 0; }
