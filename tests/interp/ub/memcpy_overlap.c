/* expect-ub: memcpy-overlap */
#include <stdio.h>
#include <string.h>
int main(void) { char buf[16] = "abcdefgh"; memcpy(buf + 2, buf, 6); puts(buf); return 0; }
