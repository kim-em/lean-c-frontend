/* const, volatile and restrict; const locals initialised. */
#include <stdio.h>
struct cs { const int id; int val; };
int copy(int *restrict dst, const int *restrict src, int n) { for (int i = 0; i < n; i++) dst[i] = src[i]; return n; }
int main(void) {
  const int k = 5;
  const int ka[3] = { 1, 2, 3 };
  volatile int v = 7;
  v += k;
  const struct cs c = { 9, 10 };
  struct cs m = { 11, 12 };
  m.val++;
  int dst[3];
  copy(dst, ka, 3);
  const char *const name = "cname";
  volatile unsigned char vb[2] = { 1, 2 };
  vb[1] ^= 3;
  printf("%d %d %d %d %d %d %s %d\n", k, v, c.id, c.val, m.id, m.val, name, vb[1]);
  printf("%d %d %d\n", dst[0], dst[1], dst[2]);
  return v;
}
