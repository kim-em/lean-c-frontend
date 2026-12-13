/* expect-ub: division-by-zero */
#include <stdio.h>
static int zero(void) { return 0; }
int main(void) { int z = zero(); printf("%d\n", 10 / z); return 0; }
