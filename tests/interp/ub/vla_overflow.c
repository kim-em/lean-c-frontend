/* expect-ub: vla-size */
/* lean-cfront: --no-check (until the checker covers VLAs) */
#include <stdio.h>
int main(void) { long n = 1L << 40; int a[n][n]; a[0][0] = 1; printf("%d\n", a[0][0]); return 0; }
