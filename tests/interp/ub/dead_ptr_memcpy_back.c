/* expect-ub: dead-object */
/* memcpy copies the bytes of a dead pointer (defined); reading them back
   as a pointer is not. */
#include <string.h>
int main(void) {
  int *p, *q;
  { int x = 1; p = &x; }
  memcpy(&q, &p, sizeof q);
  return q != 0;
}
