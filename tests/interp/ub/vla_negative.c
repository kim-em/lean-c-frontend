/* expect-ub: vla-size */
/* lean-cfront: --no-check (until the checker covers VLAs) */
#include <stdio.h>
static int g(void) { return -3; }
int main(void) { int a[g()][2]; printf("%zu\n", sizeof a); return 0; }
