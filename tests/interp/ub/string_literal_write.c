/* expect-ub: modify-const */
#include <stdio.h>
int main(void) { char *s = "hello"; s[0] = 'j'; puts(s); return 0; }
