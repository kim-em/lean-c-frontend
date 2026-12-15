/* The types GCC gives bit-fields and their values, checked at compile
   time: a field wider than int whose declared type is wider computes in a
   type of exactly its width, which no association names and which has the
   size of the next standard type; a field as wide as its declared type
   keeps it; a long of width 32 is an int, of width 16 a short. The values
   of assignments, increments and comma expressions have the field's type,
   and the usual arithmetic conversions with a narrower type keep it. The
   checker must accept the arithmetic in those types. */
int printf(const char *, ...);
struct w { unsigned long x : 40; long y : 33; long z : 63; long full : 64; long a : 32;
           unsigned long b : 32; long g : 16; long long e : 40; unsigned long u : 48;
           unsigned f : 5; };
extern struct w s;
#define IS(e, T) _Generic((e), T: 1, default: 0)
#define OTHER(e) _Generic((e), int: 0, unsigned: 0, long: 0, unsigned long: 0, \
  long long: 0, unsigned long long: 0, short: 0, unsigned short: 0, default: 1)
_Static_assert(OTHER(s.x) && OTHER(s.x + 0) && OTHER(-s.y) && OTHER(s.z * 2), "width types");
_Static_assert(OTHER(s.x + s.y) && OTHER(s.y + 1u) && OTHER(s.x + s.u) && OTHER(s.e + 0), "common");
_Static_assert(IS(s.x + 1L, long) && IS(s.x + 1UL, unsigned long) && IS(s.x + 1LL, long long), "wider");
_Static_assert(IS(s.full, long) && IS(s.full + 0, long) && IS(s.a, int) && IS(s.b, unsigned), "standard");
_Static_assert(IS(s.g, short) && IS(s.g + 0, int) && OTHER(s.f) && IS(s.f + 0, int), "narrow");
_Static_assert(OTHER(s.x = 1) && OTHER(s.x++) && OTHER((0, s.x)) && IS((0, s.f) - 1, int), "values");
_Static_assert(sizeof(s.x + 0) == 8 && sizeof(s.y + 0) == 8 && sizeof((0, s.g)) == 2, "sizes");
int main(void) {
  struct w t = { 0xffffffffffUL, -1, 5, 6, -7, 8, 9, -10, 11, 3 };
  unsigned long r = t.x + 1;
  long q = t.y * 2 + t.z;
  t.x += 3; t.y -= 1; t.u <<= 2; t.e++; --t.x;
  printf("%lu %ld %lu %ld\n", r, q, t.x + t.u, (long)(t.e + t.a));
  switch (t.x) { case -1: return 1; default: break; }
  return (int)(t.x == -1) + (t.f - 4 < 0);
}
