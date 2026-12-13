/* expect-ub: out-of-bounds */
/* lean-cfront: --no-check (until the checker covers VLAs) */
#include <stdio.h>
int main(void) { int n = 3; int a[2][n]; a[0][0] = 0; int (*p)[n] = a; printf("%d\n", p[0][n]); return 0; }
