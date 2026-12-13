/* expect-ub: vla-size */
/* lean-cfront: --no-check (until the checker covers VLAs) */
#include <stdio.h>
int main(void) { int n = -1; typedef char T[n]; printf("%d\n", n); return 0; }
