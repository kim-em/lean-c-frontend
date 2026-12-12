/* expect-ub: ctype-domain */
/* The argument of a <ctype.h> function must be EOF or representable as
   unsigned char (C11 7.4p1). */
#include <ctype.h>
#include <stdio.h>
int main(void) {
  printf("%d\n", (isalpha)(300));
  return 0;
}
