/* expect-ub: unsequenced */
#include <stdio.h>
int main(void) { int a[4] = {0}; int i = 1; a[i] = i++; printf("%d %d\n", a[1], a[2]); return 0; }
