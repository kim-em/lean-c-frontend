/* expect-ub: signed-overflow */
#include <stdio.h>
int main(void) { int m = -2147483647 - 1; printf("%d\n", -m); return 0; }
