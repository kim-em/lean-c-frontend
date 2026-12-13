/* expect-ub: invalid-bool */
#include <stdio.h>
#include <string.h>
int main(void) {
  _Bool b;
  unsigned char two = 2;
  memcpy(&b, &two, 1);
  if (b) puts("true");
  return 0;
}
