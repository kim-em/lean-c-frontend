/* NaNs stored, copied as bytes and through unions, and read back as
   floating values: what is observed does not depend on the payload. */
#include <stdio.h>
#include <string.h>
union U { double d; float f; };
int main(void) {
  volatile double z = 0.0;
  double a = z / z, b;
  memcpy(&b, &a, sizeof b);
  union U u, v;
  u.d = a;
  v = u;
  float fn = (float)b;
  printf("%d %d %d %d\n", b != b, v.d != v.d, fn != fn, a == a);
  return 0;
}
