/* expect-ub: vla-size */
#include <stdio.h>
int main(void) { int n = -1; typedef char T[n]; printf("%d\n", n); return 0; }
