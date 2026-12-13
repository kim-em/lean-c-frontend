/* expect-ub: unsequenced */
#include <stdio.h>
int main(void) { int i = 0; int r = (i = 1) + i; printf("%d\n", r); return 0; }
