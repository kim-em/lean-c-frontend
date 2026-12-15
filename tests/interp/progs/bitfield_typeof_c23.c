/* lean-cfront: -std=c23 */
/* C23 typeof of bit-field values (not of bit-fields, a constraint
   violation): the value of a field narrower than its declared type has
   GCC's integer type of its width, so typeof declares objects of that
   type; arithmetic on a 40-bit one wraps at 40 bits. */
#include <stdio.h>
struct S { unsigned long x : 40; int g : 5; long h : 16; } s = { 0xffffffffffUL, -3, -2 };
typeof(s.x + 1) a = 0xffffffffffUL;
typeof_unqual((0, s.g)) b = 15;
int main(void) {
  typeof((0, s.h)) c = s.h;
  b = b + 1;
  printf("%lu %d %d %zu %zu %zu\n", (unsigned long)(a + 1), b, c, sizeof a, sizeof b, sizeof c);
  printf("%d %d\n", _Generic(c, short: 1, default: 0), _Generic(a, unsigned long: 0, default: 1));
  return (int)(a & 3);
}
