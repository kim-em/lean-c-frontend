/* expect-ub: null-dereference */
#include <stdio.h>
#include <stddef.h>
static int get(int *p) { return *p; }
int main(void) { printf("%d\n", get(NULL)); return 0; }
