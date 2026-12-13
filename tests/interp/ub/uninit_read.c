/* expect-ub: indeterminate-read */
#include <stdio.h>
int main(void) { int x; int *p = &x; printf("%d\n", *p + 1); return 0; }
