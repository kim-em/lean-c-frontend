/* Pointers copied through memcpy and unsigned char buffers, then reused. */
#include <stdio.h>
#include <string.h>
int main(void) {
  int x = 41;
  int *p = &x, *q, *r;
  unsigned char buf[sizeof p];
  memcpy(buf, &p, sizeof p);
  memcpy(&q, buf, sizeof q);
  *q += 1;
  printf("%d %d\n", x, q == p);
  unsigned char *src = (unsigned char *)&p, *dst = (unsigned char *)&r;
  for (size_t i = 0; i < sizeof p; i++) dst[i] = src[i];
  *r *= 2;
  printf("%d %d\n", x, *r);
  int *arr[2] = { &x, 0 }; int *copy[2];
  memmove(copy, arr, sizeof arr);
  printf("%d %d\n", *copy[0], copy[1] == 0);
  struct { int *ptr; int v; } s1 = { &x, 5 }, s2;
  memcpy(&s2, &s1, sizeof s1);
  printf("%d %d\n", *s2.ptr, s2.v);
  return 0;
}
