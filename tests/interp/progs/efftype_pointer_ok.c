/* Pointer objects read through lvalues of their own type, a qualified
   version of it, or a character type (C11 6.5p7). */
#include <stdio.h>
#include <string.h>
int main(void) {
  int x = 5;
  int *p = &x;
  int *const *cq = &p;
  const int *const *ccq = (const int *const *)&p;
  unsigned char bytes[sizeof p];
  memcpy(bytes, &p, sizeof p);
  int *r;
  memcpy(&r, bytes, sizeof r);
  printf("%d %d %d\n", **cq, **ccq, *r);
  return 0;
}
