/* expect-floating: free 13:20 */ /* expect-exit: 0 */
/* A NaN built from its bits has the payload it was given, and its bytes
   can be read (no free result before line 13). Converted to another
   format, its payload is no longer one C fixes (a conversion is not an
   exact operation), so the conversion is reported free. */
#include <string.h>
int main(void) {
  unsigned long long u = 0x7ff8000000000123ull, v;
  double d;
  memcpy(&d, &u, 8);
  memcpy(&v, &d, 8);
  unsigned w;
  float f = (float)d;
  memcpy(&w, &f, 4);
  return v != u || (w & 0x7fc00000u) != 0x7fc00000u;
}
