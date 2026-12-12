/* expect-ub: shift-count */
#include <stdio.h>
int main(void) { int n = -1; int x = 8 >> n; printf("%d\n", x); return 0; }
