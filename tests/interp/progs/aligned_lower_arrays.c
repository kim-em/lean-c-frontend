/* `aligned` does not lower the alignment of an array object whose bound
   the initialiser gives (the type is incomplete at the attribute), at any
   scope, but does when an earlier declaration gave the bound: as GCC 14
   on x86-64 and AArch64 (#350 review). */
#include <stdio.h>
long a[] __attribute__((aligned(2))) = {1};
extern long b[2] __attribute__((aligned(2))); long b[] __attribute__((aligned(2)));
int main(void) {
  long c[] __attribute__((aligned(2))) = {1, 2};
  static long d[] __attribute__((aligned(2))) = {1};
  printf("%zu %zu %zu %zu\n", __alignof__(a), __alignof__(b), __alignof__(c), __alignof__(d));
  return (int)(c[0] + d[0]);
}
