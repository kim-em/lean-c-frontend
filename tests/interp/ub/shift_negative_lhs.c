/* expect-ub: shift-overflow */
#include <stdio.h>
int main(void) { int v = -1; int x = v << 3; printf("%d\n", x); return 0; }
