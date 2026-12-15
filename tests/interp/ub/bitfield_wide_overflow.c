/* expect-ub: signed-overflow */
/* A signed bit-field of 33 bits computes in a type of 33 bits (GCC), so
   its maximum plus one overflows. */
#include <stdio.h>
struct s { long y : 33; };
int main(void) { struct s v = { (1L << 32) - 1 }; long r = v.y + 1; printf("%ld\n", r); return 0; }
