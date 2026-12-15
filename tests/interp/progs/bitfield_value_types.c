/* The type of a bit-field's value, as GCC gives it: the declared type when
   the field is as wide; else a standard type of exactly its width when
   there is one (a long of width 32 is an int, of width 16 a short), which
   _Generic and sizeof see; and it promotes by the width (C11 6.3.1.1p2).
   The values of assignments, compound assignments, increments, comma and
   statement expressions of a bit-field have the field's type too, so an
   unsigned field narrower than int promotes to int. */
#include <stdio.h>

struct n {
  unsigned f : 5;
  long g : 16;
  long a : 32;
  unsigned long b : 32;
  int c : 8;
  unsigned long d : 8;
  long long ll : 64;
  _Bool z : 1;
  signed char sc : 8;
  char ch : 8;
};

#define T(e) _Generic((e), _Bool: "_Bool", char: "char", signed char: "schar", \
  unsigned char: "uchar", short: "short", unsigned short: "ushort", int: "int", \
  unsigned: "unsigned", long: "long", unsigned long: "ulong", long long: "llong", \
  unsigned long long: "ullong", default: "other")

int main(void) {
  struct n s = { 3, -2, -5, 7, -1, 200, -9, 1, -3, 'a' };
  int c = 1;
  long r;
  printf("%s %s %s %s %s %s\n", T(s.f), T(s.g), T(s.a), T(s.b), T(s.c), T(s.d));
  printf("%s %s %s %s\n", T(s.ll), T(s.z), T(s.sc), T(s.ch));
  printf("%s %s %s %s\n", T(s.f + 0), T(s.g + 0), T(s.a + 0), T(s.b + 0));
  printf("%s %s %s\n", T((0, s.g)), T(s.g = 1), T(s.d++));
  printf("%zu %zu %zu %zu\n", sizeof((0, s.g)), sizeof(s.a = 1), sizeof((0, s.d)), sizeof(s.ll += 1));
  s.g = -2;
  /* An unsigned field of 5 bits promotes to int, however its value is
     reached. */
  r = s.f - 4; printf("read %ld\n", r);
  r = (0, s.f) - 4; printf("comma %ld\n", r);
  r = (s.f = 3) - 4; printf("assign %ld\n", r);
  r = (s.f += 0) - 4; printf("compound %ld\n", r);
  r = s.f++ - 4; printf("postinc %ld\n", r);
  r = ++s.f - 6; printf("preinc %ld\n", r);
  r = s.f-- - 6; printf("postdec %ld\n", r);
  r = (c ? s.f : s.f) - 6; printf("cond %ld\n", r);
  r = ({ s.f; }) - 6; printf("stmtexpr %ld\n", r);
  r = (c ? s.f : 1u) - 6; printf("cond-unsigned %ld\n", r);
  /* A long of width 32 computes in int. */
  r = s.a * 2; printf("a %ld %d\n", r, s.a + 0 < 0);
  r = (long)(s.b + 0u) - 8; printf("b %ld\n", r);
  return (int)(s.f + 0) - 5;
}
