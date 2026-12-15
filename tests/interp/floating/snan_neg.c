/* expect-floating: free 9:14 */
/* -x is exact, but a signalling NaN operand lets C give any result
   (C11 F.2.1). */
#include <string.h>
int main(void) {
  unsigned long long u = 0x7ff0000000000001ULL;
  double x;
  memcpy(&x, &u, sizeof x);
  double y = -x;
  return y == y;
}
