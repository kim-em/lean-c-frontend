/* expect-floating: free 18:14 */ /* expect-exit: 0 */
/* The 6 bytes after an x87 long double's 10 are unspecified after a store
   (GCC's fstpt leaves them as they were: here 0x55). Copied into the low
   byte of a quiet NaN's payload, they are copied without being observed
   (no free result before line 18), but reading the NaN they are part of
   observes them: a free result there, whatever bytes the interpreter
   chose (zero). */
#include <string.h>
int main(void) {
  long double x;
  memset(&x, 0x55, sizeof x);
  x = 1.0L;
  unsigned char c[16];
  memcpy(c, &x, 16);
  unsigned long long u = 0x7ff8000000000000ull;
  memcpy(&u, &c[10], 1);
  double d; memcpy(&d, &u, 8);
  double e = d;
  memcpy(&u, &e, 8);
  return (u & 0xffffffffffffff00ull) != 0x7ff8000000000000ull || c[0] != 0;
}
