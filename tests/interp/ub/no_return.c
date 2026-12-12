/* expect-ub: no-return-value */
#include <stdio.h>
static int maybe(int x) { if (x) return 1; }
int main(void) { int v = maybe(0); printf("%d\n", v); return 0; }
