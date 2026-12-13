/* expect-ub: shift-count */
#include <stdio.h>
int main(void) { int n = 32; unsigned x = 1u << n; printf("%u\n", x); return 0; }
