/* expect-floating: free 11:16 */ /* expect-exit: 0 */
/* The bytes of a NaN computed by arithmetic are read: they are the NaN the
   interpreter computed (the target's default NaN), but C leaves the
   payload open (any quiet NaN is permitted), so the division is reported
   free. Its bytes read as an integer are a NaN's. */
#include <stdio.h>
#include <string.h>
int main(void) {
  volatile double z = 0.0;
  double ok = z + 1;
  double n = z / z;
  unsigned long long u;
  memcpy(&u, &n, sizeof u);
  printf("%llx\n", u);
  return (u & 0x7ff8000000000000ull) != 0x7ff8000000000000ull || ok != 1;
}
