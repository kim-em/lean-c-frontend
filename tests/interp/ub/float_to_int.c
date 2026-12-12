/* expect-ub: float-to-int-overflow */
#include <stdio.h>
int main(void) { double d = 1e10; int i = (int)d; printf("%d\n", i); return 0; }
