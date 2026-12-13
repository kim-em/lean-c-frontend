/* Copying indeterminate bytes through character objects is allowed when the
   source's address is taken (a byte-wise copy of an object
   representation), and a local that was stored into is initialised even
   when the value stored is indeterminate. */
#include <stdio.h>
struct S { char c; int i; };
int main(void) {
  struct S s, t;
  s.c = 1;
  s.i = 2;
  unsigned char *src = (unsigned char *)&s, *dst = (unsigned char *)&t;
  for (unsigned k = 0; k < sizeof s; k++) {
    unsigned char b = src[k];
    unsigned char b2 = b;
    dst[k] = b2;
  }
  printf("%d %d\n", t.c, t.i);
  return 0;
}
