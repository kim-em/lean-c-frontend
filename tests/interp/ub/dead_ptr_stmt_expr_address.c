/* expect-ub: dead-object */
/* `&({ x; })` is the address of `x` (#392, as in GCC): here of an object
   whose block has ended. */
#include <stdio.h>
int main(void) { int *p; { int x = 7; p = &({ x; }); } printf("%d\n", *p); return 0; }
