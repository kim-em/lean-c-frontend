/* expect-ub: out-of-bounds */
#include <stdio.h>
#include <stdlib.h>
int main(void) { char *p = malloc(8); for (int i = 0; i < 8; i++) p[i] = 'a'; char *q = p + 8; *q = 0; printf("%c\n", p[0]); return 0; }
