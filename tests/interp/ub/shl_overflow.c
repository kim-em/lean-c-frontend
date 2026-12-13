/* expect-ub: shift-overflow */
#include <stdio.h>
int main(void) { int v = 3; int x = v << 30; printf("%d\n", x); return 0; }
