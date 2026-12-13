/* __int128 constants beyond the range of long long: in expressions, static
   initialisers and case labels. */
#include <stdio.h>
__extension__ typedef unsigned __int128 u128;
__extension__ typedef __int128 i128;
static u128 big = (u128)1 << 100;
static i128 neg = -((i128)1 << 90) - 12345;
static i128 most = -(i128)(((u128)1 << 127) - 1) - 1;
static u128 all = ~(u128)0;
static void show(const char *n, u128 v) {
  printf("%s %016llx%016llx\n", n, (unsigned long long)(v >> 64), (unsigned long long)v);
}
static int which(i128 v) {
  switch (v) {
  case (i128)1 << 64: return 1;
  case ((i128)1 << 64) + 1: return 2;
  case -((i128)1 << 70): return 3;
  case (i128)0x7fffffffffffffffLL + 1: return 4;
  default: return 0;
  }
}
int main(void) {
  u128 x = (u128)1 << 100;
  i128 y = -((i128)1 << 64) * 3;
  show("big", big); show("neg", (u128)neg); show("most", (u128)most);
  show("all", all); show("x", x); show("y", (u128)y);
  printf("%d %d %d %d %d\n", which((i128)1 << 64), which(((i128)1 << 64) + 1),
         which(-((i128)1 << 70)), which((i128)1 << 63), which(5));
  return x == big && y < 0;
}
