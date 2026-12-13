/* expect-unsupported: nan-payload */
/* The bits of a NaN produced by arithmetic are inspected: its payload is
   unspecified, and the interpreter does not enumerate the payloads. */
#include <stdio.h>
#include <string.h>
int main(void) {
  volatile double z = 0.0;
  double n = z / z;
  unsigned long long u;
  memcpy(&u, &n, sizeof u);
  printf("%llx\n", u);
  return 0;
}
