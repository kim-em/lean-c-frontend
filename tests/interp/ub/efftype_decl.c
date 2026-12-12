/* expect-ub: effective-type */
#include <stdio.h>
int main(void) { int i = 1065353216; float *fp = (float *)&i; printf("%f\n", *fp); return 0; }
