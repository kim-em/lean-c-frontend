/* expect-ub: effective-type */
#include <stdio.h>
#include <stdlib.h>
int main(void) { void *m = malloc(4); *(int *)m = 1065353216; float f = *(float *)m; printf("%f\n", f); return 0; }
