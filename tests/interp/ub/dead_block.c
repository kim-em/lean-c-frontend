/* expect-ub: dead-object */
#include <stdio.h>
int main(void) { int *p; { int x = 7; p = &x; } printf("%d\n", *p); return 0; }
