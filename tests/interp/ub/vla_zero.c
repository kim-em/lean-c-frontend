/* expect-ub: vla-size */
#include <stdio.h>
int main(void) { int n = 0; int a[n]; printf("%zu\n", sizeof a); return 0; }
