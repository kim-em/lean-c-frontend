/* expect-ub: shift-count */
/* A bit-field of 40 bits computes in a type of 40 bits (GCC), so a shift by
   40 is out of range. */
#include <stdio.h>
struct s { unsigned long x : 40; };
int main(void) { struct s v = { 1 }; int n = 40; unsigned long r = v.x << n; printf("%lu\n", r); return 0; }
