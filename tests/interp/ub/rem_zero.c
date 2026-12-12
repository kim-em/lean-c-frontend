/* expect-ub: division-by-zero */
#include <stdio.h>
int main(void) { unsigned z = 0; printf("%u\n", 10u % z); return 0; }
