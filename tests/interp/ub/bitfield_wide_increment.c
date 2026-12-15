/* expect-ub: signed-overflow */
/* The increment of a signed bit-field of 48 bits is computed in its type of
   48 bits (GCC), where the maximum plus one overflows. */
#include <stdio.h>
struct s { long v : 48; };
int main(void) { struct s x = { (1L << 47) - 1 }; x.v++; printf("%ld\n", (long)x.v); return 0; }
