/* expect-ub: signed-overflow */
#include <stdio.h>
int main(void) { int m = -2147483647 - 1; int one = 1; printf("%d\n", m - one); return 0; }
