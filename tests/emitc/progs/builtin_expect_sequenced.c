/* __builtin_expect whose operands have side effects is printed as the
   statement expression it lowers to, the hint's evaluation first, then the
   value (#400): the output must give GCC's results. */
#include <stdio.h>
long k, hint, j = 3;
long v(void) { return 1; }
static long twice(long *p) { return __builtin_expect((*p)++, 0) + __builtin_expect(*p, (*p)++); }
int main(void) {
  long r = __builtin_expect(v(), (hint = 1, 1L));
  long x = 1;
  x = __builtin_expect(x++, 1L);
  long y = __builtin_expect(j++, j++);
  long z = 5;
  long t = twice(&z);
  if (__builtin_expect(v(), k++)) k += 10;
  printf("%ld %ld %ld %ld %ld %ld %ld\n", r, hint, x, y, j, t, k);
  return (int)(r + hint + x + z);
}
