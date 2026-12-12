/* expect-ub: misaligned-access */
#include <stdio.h>
#include <stdlib.h>
int main(void) { char *buf = malloc(16); int *p = (int *)(buf + 1); *p = 1; printf("%d\n", buf[1]); return 0; }
