/* Bit-fields wider than int: GCC computes in a type of exactly the field's
   width when the declared type is wider (unsigned long x : 40 wraps at
   2^40), and in the declared type when the field is as wide; a long of
   width 32 is an int. The value of an assignment, compound assignment,
   increment, comma or statement expression of such a field has the
   field's type, and so does the common type of the usual arithmetic
   conversions with a narrower type. */
#include <stdio.h>
#include <stdarg.h>

struct w {
  unsigned long x : 40;
  long y : 33;
  long z : 40;
  unsigned long u : 63;
  long s : 63;
  long full : 64;
  unsigned long ufull : 64;
  long a : 32;
  unsigned long b : 32;
  long long e : 40;
  unsigned long long f : 48;
  unsigned long u33 : 33;
  long v : 48;
  __int128 q : 100;
  unsigned __int128 r : 70;
  __int128 q64 : 64;
  unsigned __int128 r64 : 64;
};

#define T(e) _Generic((e), int: "int", unsigned: "unsigned", long: "long", \
  unsigned long: "ulong", long long: "llong", unsigned long long: "ullong", \
  __int128: "i128", unsigned __int128: "u128", default: "other")

static unsigned long va_u(int n, ...) {
  va_list ap; va_start(ap, n);
  unsigned long r = va_arg(ap, unsigned long);
  va_end(ap);
  return r;
}
static long va_s(int n, ...) {
  va_list ap; va_start(ap, n);
  long r = va_arg(ap, long);
  va_end(ap);
  return r;
}
static unsigned long hi(unsigned __int128 v) { return (unsigned long)(v >> 64); }
static unsigned long lo(unsigned __int128 v) { return (unsigned long)v; }

int main(void) {
  struct w s = {0};
  int m1 = -1, c = 1;
  const unsigned long M40 = (1UL << 40) - 1;
  s.x = M40; s.y = (1L << 32) - 1; s.z = -5; s.u = (1UL << 63) - 1; s.s = -3;
  s.full = -7; s.ufull = ~0UL; s.a = -2; s.b = 0xffffffffu; s.e = -9;
  s.f = (1ULL << 48) - 1; s.u33 = 1; s.v = -3;
  s.q = -1; s.r = ~(unsigned __int128)0; s.q64 = -11; s.r64 = ~0UL;

  /* The types the operators compute in. */
  printf("%s %s %s %s %s %s\n", T(s.x + 0), T(+s.y), T(-s.u), T(~s.s), T(s.full + 0), T(s.ufull + 0));
  printf("%s %s %s %s %s %s\n", T(s.a + 0), T(s.b + 0), T(s.e + 0), T(s.f + 0), T(s.q64 + 0), T(s.r64 + 0));
  printf("%s %s %s %s %s\n", T(s.x), T(s.a), T(s.b), T(s.full), T(s.x + 1L));
  printf("%s %s %s %s\n", T(s.x + 1UL), T(s.x + 1LL), T(s.q + 0), T(s.q + (__int128)0));
  printf("%zu %zu %zu %zu %zu\n", sizeof(s.x + 0), sizeof(s.y + 0), sizeof(s.e + 0), sizeof(s.q + 0), sizeof(s.q64 + 0));

  /* Unsigned arithmetic wraps at the field's width. */
  printf("%lu %lu %lu %lu\n", (unsigned long)(s.x + 1), (unsigned long)(s.x * 2), (unsigned long)(-s.x), (unsigned long)(~s.x));
  printf("%lu %lu %lu\n", (unsigned long)(s.x + s.x), (unsigned long)(s.x << 1), (unsigned long)(s.x >> 1));
  printf("%lu %lu %lu\n", (unsigned long)(s.u + 1), (unsigned long)(s.f + 1), (unsigned long)(s.x + 1UL));
  printf("%d %d %d\n", s.x + 1 > s.x, s.x + 1 == 0, s.x == M40);
  /* A negative operand converts to the field's type. */
  printf("%d %lu %lu %lu %lu\n", s.x == m1, (unsigned long)(s.x + m1), (unsigned long)(s.x / m1),
         (unsigned long)(s.x % m1), (unsigned long)(s.x & m1));
  printf("%lu %lu\n", (unsigned long)(c ? s.x : m1), (unsigned long)(c ? s.u33 - 2 : 0));
  /* Mixed widths and signedness: the wider wins, unsigned at equal width. */
  printf("%s %s %s %s %s\n", T(s.x + s.y), T(s.y + 1u), T(s.z + s.x), T(s.v + s.x), T(s.y + s.u33));
  printf("%lu %d %ld %lu\n", (unsigned long)(s.z + s.x), s.y + s.u33 > 0, (long)(s.v + s.x), (unsigned long)(s.y + s.u33));
  printf("%ld %ld %ld %ld\n", (long)(s.y - 1u), (long)(s.y * 1), (long)(s.z - 1), (long)(s.s + 1));
  /* The full-width fields compute in their declared types. */
  printf("%ld %lu %d %u %ld\n", s.full + 1, s.ufull + 1, s.a - 1, s.b + 1, (long)(s.e - 1));
  printf("%lu %lu\n", (unsigned long)(s.q64 + 1), (unsigned long)(s.r64 + 1));
  /* 128-bit declared types. */
  unsigned __int128 rr = s.r + 1, rq = (unsigned __int128)(s.q - 1);
  printf("%lx %lx %lx %lx\n", hi(rr), lo(rr), hi(rq), lo(rq));
  printf("%lx %lx\n", hi(s.r), lo(s.r));

  /* Values of assignments, increments, comma and statement expressions. */
  unsigned long t1 = (s.x = 0xffffffffffffUL) + 1;
  s.x = M40;
  unsigned long t2 = (s.x += 0) + 1;
  unsigned long t3 = s.x++ + 1;
  unsigned long t4 = ++s.x + M40;
  s.x = M40;
  unsigned long t5 = (0, s.x) + 1;
  unsigned long t6 = ({ s.x; }) + 1;
  printf("%lu %lu %lu %lu %lu %lu %lu\n", t1, t2, t3, t4, t5, t6, (unsigned long)s.x);
  printf("%s %s %s\n", T(s.x = 1), T((0, s.x)), T(s.x++));
  s.x = M40;
  s.x += m1;
  printf("%lu\n", (unsigned long)s.x);
  s.x -= m1;
  printf("%lu\n", (unsigned long)s.x);
  s.x <<= 1;
  printf("%lu\n", (unsigned long)s.x);

  /* Passed to a variadic function, and to a prototype. */
  s.x = M40;
  printf("%lu %lu %ld %ld\n", va_u(1, s.x), va_u(1, s.x + 1), va_s(1, s.z), va_s(1, s.z + 1));
  printf("%lu %ld\n", (unsigned long)s.x, (long)s.y);

  /* A switch converts its case values to the promoted type. */
  switch (s.x) {
  case -1: puts("case -1"); break;
  default: puts("default"); break;
  }
  return (int)(s.x + 1);
}
