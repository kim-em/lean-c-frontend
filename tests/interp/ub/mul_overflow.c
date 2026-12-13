/* expect-ub: signed-overflow */
#include <stdio.h>
int main(void) { long a = 4000000000L; long b = a * a * a; printf("%ld\n", b); return 0; }
