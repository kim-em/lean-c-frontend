/* expect-unsupported: vla-large */
/* lean-cfront: --no-check (until the checker covers VLAs) */
#include <stdio.h>
int main(void) { long n = 1L << 27; int a[n]; a[0] = 1; printf("%d\n", a[0]); return 0; }
