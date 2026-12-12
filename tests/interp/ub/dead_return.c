/* expect-ub: dead-object */
#include <stdio.h>
static int *escape(void) { int local = 3; int *p = &local; return p; }
int main(void) { int *p = escape(); printf("%d\n", *p); return 0; }
