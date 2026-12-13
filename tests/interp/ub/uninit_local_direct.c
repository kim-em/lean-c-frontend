/* expect-ub: indeterminate-read */
#include <stdio.h>
int main(void) { int a[3]; a[0] = 1; a[2] = 3; int s = a[0] + a[1] + a[2]; printf("%d\n", s); return 0; }
