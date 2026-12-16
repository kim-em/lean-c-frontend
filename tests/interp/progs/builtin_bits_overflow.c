/* The bit builtins in integer constant expressions (#104), the typed
   overflow builtins and the _p predicates (#110). */
#include <stdio.h>
#include <limits.h>
static unsigned mask = __builtin_bswap32(1u);
static int sel(unsigned x) {
  switch (x) {
  case __builtin_popcount(7u): return 1;
  case __builtin_clzll(1ull): return 2;
  case __builtin_ctzl(16ul): return 4;
  }
  return 0;
}
_Static_assert(__builtin_bswap16(0x1234) == 0x3412, "bswap16");
_Static_assert(__builtin_bswap64(1) == 1ull << 56, "bswap64");
enum { E = __builtin_popcountll(~0ull) };
int arr[__builtin_ctz(16u)];
_Static_assert(sizeof arr == 4 * sizeof(int), "ctz");
_Static_assert(__builtin_clz(1u) == 31, "clz");
_Static_assert(__builtin_constant_p(__builtin_popcount(3u)), "constant_p");
_Static_assert(__builtin_add_overflow_p(INT_MAX, 1, (int)0), "add_p");
_Static_assert(__builtin_sub_overflow_p(0, 1, 0ULL), "sub_p");
_Static_assert(!__builtin_mul_overflow_p(65535, 65537, 0u), "mul_p");
int *np = __builtin_popcount(0u);
enum En { E0 };
struct S { int b : 3; unsigned u : 5; long long w : 40; enum En e : 2; } s;
static int calls;
static int g(void) { return ++calls; }
int main(int argc, char **argv) {
  (void)argv;
  int r; long lr; unsigned long long ur; unsigned ur32;
  int one = argc;
  printf("%u %d %d %d %d %d\n", mask, sel(3), sel(63), sel(4), E, np == 0);
  /* Bit-fields: the range is that of the width. */
  printf("%d %d %d\n", __builtin_add_overflow_p(3, 0, s.b), __builtin_add_overflow_p(3, one, s.b),
         __builtin_add_overflow_p(31, one, s.u));
  printf("%d %d\n", __builtin_add_overflow_p(1LL << 39, 0, s.w), __builtin_add_overflow_p((1LL << 39) - one, one, s.w));
  printf("%d %d\n", __builtin_add_overflow_p(1, one, s.e), __builtin_add_overflow_p(2, one, s.e));
  printf("%d\n", __builtin_mul_overflow_p(1 << 20, one << 12, (int)0));
  /* The third operand is evaluated, for its side effects. */
  int x = 0;
  int q = __builtin_add_overflow_p(one, 2, x++);
  printf("%d %d\n", q, x);
  q = __builtin_sub_overflow_p(one, 2, (unsigned)g());
  printf("%d %d\n", q, calls);
  /* The typed forms. */
  q = __builtin_sadd_overflow(INT_MAX, one, &r);
  printf("%d %d\n", q, r);
  q = __builtin_ssubl_overflow(-5L, 10L * one, &lr);
  printf("%d %ld\n", q, lr);
  q = __builtin_umulll_overflow(1ull << 63, 2ull * one, &ur);
  printf("%d %llu\n", q, ur);
  q = __builtin_uadd_overflow(UINT_MAX, (unsigned)one, &ur32);
  printf("%d %u\n", q, ur32);
  q = __builtin_smulll_overflow(LLONG_MAX, -one, (long long *)&ur);
  printf("%d %lld\n", q, (long long)ur);
  /* Run-time bit builtins. */
  unsigned v = 0x80u * (unsigned)one;
  printf("%d %d %d %x\n", __builtin_clz(v), __builtin_ctz(v), __builtin_popcount(v | 3u), __builtin_bswap32(v));
  return 0;
}
