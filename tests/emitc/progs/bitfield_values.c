/* Bit-field promotions, the value of bit-field assignments, enum and long bit-fields. */
#include <stdio.h>
enum e { E0, E1, E2, E3 };
struct bf { unsigned u3 : 3; int s3 : 3; unsigned long ul5 : 5; unsigned long ul40 : 40;
            enum e en : 2; unsigned long long ull33 : 33; _Bool b : 1; };
union ub { unsigned char raw; struct { unsigned lo : 4, hi : 4; }; };
static union ub gu = { .raw = 0xa5 };
int main(void) {
  struct bf s = { 5, -2, 31, 0xffffffffffUL, E3, 0x1ffffffffULL, 1 };
  printf("%d %d %ld\n", s.u3 - 6 < 0, s.s3 - 6, (long)(s.ul5 - 32));
  printf("%d %d\n", (int)sizeof(s.u3 + 0), (int)sizeof(s.ul40 + 0));
  /* Not checked: GCC does arithmetic on a bit-field wider than int in a type
     of the field's width (s.ul40 + 1 wraps to 0); the elaborator uses the
     declared type. */
  printf("%lu\n", (unsigned long)s.ul40);
  int r = (s.u3 = 9);
  int t = (s.s3 = 5);
  int q = ++s.u3;
  int w = s.u3++;
  printf("%d %d %d %d %u %d\n", r, t, q, w, s.u3, s.en);
  s.en = E1; s.b = 7;
  printf("%d %d %u %u\n", s.en == E1, s.b, gu.lo, gu.hi);
  union ub l = { .raw = 0x3c };
  l.hi = 0xf;
  printf("%x\n", l.raw);
  return s.u3 + s.s3;
}
