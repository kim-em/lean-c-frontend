/* expect-floating: free 10:16 */
/* An operation that is not exact, with a signalling NaN operand: any
   result is permitted (C11 F.2.1). The -x before it is exact, so forced. */
#include <string.h>
int main(void) {
  unsigned long long u = 0x7ff0000000000001ULL;
  double x;
  memcpy(&x, &u, sizeof x);
  double y = -x;
  double z = y + 1.0;
  return z == z;
}
