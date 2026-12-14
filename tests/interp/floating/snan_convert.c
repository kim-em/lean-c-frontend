/* expect-floating: free 8:14 */
/* Converting a signalling NaN (float to double). */
#include <string.h>
int main(void) {
  unsigned u = 0x7f800001u;
  float x;
  memcpy(&x, &u, sizeof x);
  double d = x;
  return d == d;
}
