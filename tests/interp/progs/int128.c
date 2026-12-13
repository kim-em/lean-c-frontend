/* __int128 arithmetic, conversions and static data. */
#include <stdio.h>
__int128 g = -3;
int main(void) {
  unsigned __int128 x = ((unsigned __int128)1 << 100) + 7;
  __int128 y = g * (__int128)x;
  unsigned long long lo = (unsigned long long)y, hi = (unsigned long long)(y >> 64);
  printf("%llx %llx %d\n", hi, lo, (int)(x % 1000));
  return (int)(y < 0) + 2;
}
