/* expect-ub: dead-object */
/* The value of `({ int a[2] = {1, 2}; a; })` is a pointer to the first
   element of `a`, whose lifetime ends with the statement expression (#392):
   using it is undefined (C11 6.2.4p2). */
#include <stdio.h>
int main(void) { int *p = ({ int a[2] = {1, 2}; a; }); printf("%d\n", p[1]); return 0; }
