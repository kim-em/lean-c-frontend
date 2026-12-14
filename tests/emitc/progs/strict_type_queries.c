/* lean-cfront: -std=c11 */
/* Type queries the output spells in a strict dialect, of types that need
   __extension__ there (a zero-length array, at any depth); the output
   must elaborate again in the same dialect. */
#include <stdio.h>
int main(void) {
  unsigned long a = __extension__ sizeof (int[0]);
  unsigned long b = __extension__ sizeof (int (*)[0]);
  unsigned long c = __extension__ _Alignof (int[0]);
  unsigned long d = __extension__ sizeof (char (*(*)(void))[0]);
  printf("%lu %lu %lu %lu\n", a, b, c, d);
  return 0;
}
