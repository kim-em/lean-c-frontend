/* expect-ub: dead-object */
/* free of a pointer to a dead automatic object: the read is reported. */
#include <stdlib.h>
int main(void) { int *p; { int x = 1; p = &x; } free(p); return 0; }
