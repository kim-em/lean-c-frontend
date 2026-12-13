/* expect-ub: builtin-zero */
#include <stdio.h>
int main(void) { unsigned z = 0; printf("%d\n", __builtin_clz(z)); return 0; }
