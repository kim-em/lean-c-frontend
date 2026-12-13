/* expect-unsupported: vla-large */
#include <stdio.h>
int main(void) { long n = 1L << 27; int a[n]; a[0] = 1; printf("%d\n", a[0]); return 0; }
