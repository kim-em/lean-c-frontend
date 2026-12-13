/* A pointer's representation copied into a character array: the bytes
   whose value is zero are string terminators, for strlen and printf as for
   a loop over the array. (The top two bytes of an x86-64 user-space address
   are zero.) */
#include <stdio.h>
#include <string.h>
static int x;
int main(void) {
  int *p = &x;
  unsigned char buf[sizeof p + 1];
  memcpy(buf, &p, sizeof p);
  buf[sizeof p] = 0;
  size_t n = 0;
  while (buf[n] != 0) n++;
  printf("%d %d\n", strlen((char *)buf) == n, n < sizeof p);
  unsigned char hi[3] = {0, 0, 'x'};
  memcpy(hi, (char *)&p + 6, 2);
  printf("[%.3s] %d\n", (char *)hi, (int)strlen((char *)hi));
  return 0;
}
