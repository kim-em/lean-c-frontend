/* __int128 and unsigned __int128 are integer types of rank above long long
   (GCC): promotions, the usual arithmetic conversions, constant expressions
   with 128-bit values, conversions, bit-fields, _Generic, typeof, calls,
   variadic arguments, switch and the overflow builtins. */
#include <stdarg.h>
__extension__ typedef __int128 i128;
__extension__ typedef unsigned __int128 u128;
__extension__ typedef __int128_t i128t;
__extension__ typedef __uint128_t u128t;
__extension__ typedef signed __int128 si128;
__extension__ typedef __int128 signed i128s;
__extension__ typedef __int128 unsigned u128u;
#define TY(x) _Generic((x), int: 1, unsigned: 2, long: 3, unsigned long: 4, long long: 5, \
  unsigned long long: 6, i128: 7, u128: 8, default: 0)
_Static_assert(TY((i128t)0) == 7 && TY((u128t)0) == 8 && TY((si128)0) == 7, "spellings");
_Static_assert(TY((i128s)0) == 7 && TY((u128u)0) == 8, "spellings");
/* The usual arithmetic conversions: __int128 ranks above long long. */
_Static_assert(TY((i128)1 + 1) == 7 && TY(1ULL + (i128)1) == 7, "i128 wins");
_Static_assert(TY((u128)1 + (i128)1) == 8 && TY(1ULL * (u128)1) == 8, "u128 wins");
_Static_assert(TY((i128)1 << 1) == 7 && TY(1 << (i128)1) == 1, "shifts");
_Static_assert(TY(-(u128)1) == 8 && TY(~(i128)0) == 7 && TY(!(i128)0) == 1, "unary");
_Static_assert(TY((i128)1 < 2) == 1 && TY(1 ? (i128)1 : 1ULL) == 7, "results");
/* Constant expressions at the 64- and 128-bit boundaries. */
#define U128MAX (~(u128)0)
#define I128MAX ((i128)(U128MAX >> 1))
#define I128MIN (-I128MAX - 1)
_Static_assert(U128MAX > 0xffffffffffffffffULL && U128MAX + 1 == 0, "u128 wraps");
_Static_assert(I128MAX > 0 && I128MIN < 0 && I128MIN + I128MAX == -1, "i128 range");
_Static_assert(((u128)1 << 127) >> 127 == 1 && (I128MIN >> 127) == -1, "shift by 127");
_Static_assert(((u128)0xffffffffffffffffULL + 1) == (u128)1 << 64, "carry into bit 64");
_Static_assert((i128)0x7fffffffffffffffLL * 0x7fffffffffffffffLL ==
               ((i128)1 << 126) - ((i128)1 << 64) + 1, "multiply");
_Static_assert((u128)0xffffffffffffffffULL * 0xffffffffffffffffULL ==
               ((u128)0xfffffffffffffffeULL << 64) + 1, "product");
_Static_assert((I128MIN / 3) * 3 + I128MIN % 3 == I128MIN && I128MIN % 3 == -2, "division");
_Static_assert((U128MAX / 10) == (U128MAX - 5) / 10, "unsigned division");
_Static_assert((unsigned long long)((u128)1 << 64 | 42) == 42, "narrowing");
_Static_assert((int)(i128)-1 == -1 && (unsigned)(I128MIN + 5) == 5, "narrowing signed");
_Static_assert((i128)0x1p100 == (i128)1 << 100 && -(i128)0x1.8p70 == -((i128)3 << 69), "from double");
_Static_assert((u128)3.0e38f > ((u128)1 << 127), "from float");
_Static_assert((I128MIN & 1) == 0 && (I128MAX ^ I128MIN) == -1 && (I128MAX | 1) == I128MAX, "bits");
_Static_assert(-1 < (i128)0 && !(-1 < (u128)0) && (i128)-1 < 0ULL, "comparisons");
_Static_assert(sizeof(i128) == 16 && _Alignof(u128) == 16 && sizeof((i128)1 + 1) == 16, "sizes");
_Static_assert(__SIZEOF_INT128__ == 16, "predefined");
/* Arrays sized by 128-bit expressions (enumerations: ok/int128-c23.c and
   tests/layout/enums_wide.c). */
char arr[(i128)1 << 4];
_Static_assert(sizeof arr == 16, "array size");
/* Bit-fields: a field narrower than int promotes to int; a wider one keeps
   its type. */
struct bits { i128 a : 100; u128 b : 28; i128 c : 128; u128 d : 1; } bf = { -1, 5, 3, 1 };
_Static_assert(sizeof(struct bits) == 48 && _Alignof(struct bits) == 16, "bit-field layout");
int bitfield_types(void) {
  return TY(bf.a + 0) == 7 && TY(bf.b + 0) == 1 && TY(bf.c) == 7 && TY(bf.d + 0) == 1;
}
/* typeof, mode(TI), conversions to and from every other scalar. */
typeof((i128)1 * 1U) t1;
typedef int ti __attribute__((mode(TI)));
typedef unsigned uti __attribute__((mode(TI)));
_Static_assert(TY((ti)0) == 7 && TY((uti)0) == 8, "mode(TI)");
i128 g1 = -5;
u128 g2 = 0xfedcba9876543210ULL;
double gd = (u128)1 << 100;
float gf = U128MAX;
_Bool gb = (u128)1 << 100;
/* Calls, variadic arguments, switch, increments and compound assignment. */
static u128 twice(u128 x) { return x * 2; }
i128 sum(int n, ...) {
  va_list ap;
  va_start(ap, n);
  i128 s = 0;
  for (int i = 0; i < n; i++) s += va_arg(ap, i128);
  va_end(ap);
  return s;
}
int classify(i128 x) {
  switch (x) {
  case 0: return 0;
  case (i128)1 << 100: return 1;
  case -((i128)1 << 100): return 2;
  case 1ULL << 63: return 3;
  default: return 4;
  }
}
u128 ops(u128 x, i128 y, long *p, char *s) {
  x++; --y;
  x += y; x -= 3; x *= y; x /= 7; x %= 1000; x <<= 3; x >>= 1; x &= y; x |= 1; x ^= y;
  y = x ? -y : y;
  s += (i128)2;
  long d = p - (long *)0 + (i128)1;
  i128 m = (i128)(long)p;
  u128 r;
  if (__builtin_add_overflow(x, y, &r) || __builtin_mul_overflow(x, 3, &y)
      || __builtin_sub_overflow((long)d, m, &r))
    return twice(r);
  return sum(3, (i128)1, y, (i128)x) + (u128)*s + gd + gf;
}
