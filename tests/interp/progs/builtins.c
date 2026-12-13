/* GCC builtins. */
#include <stdio.h>
int main(void) {
  printf("%d %d %d\n", __builtin_clz(1u), __builtin_clzl(1ul << 40), __builtin_clzll(0x8000000000000000ull));
  printf("%d %d %d\n", __builtin_ctz(8u), __builtin_ctzl(1ul << 50), __builtin_ctzll(3ull));
  printf("%d %d %d\n", __builtin_popcount(0xffu), __builtin_popcountl(0xf0f0ul), __builtin_popcountll(~0ull));
  printf("%x %x %llx\n", __builtin_bswap16(0x1234), __builtin_bswap32(0x12345678u), (unsigned long long)__builtin_bswap64(0x0102030405060708ull));
  int r; long lr; unsigned char uc;
  int o = __builtin_add_overflow(2147483647, 1, &r); printf("%d %d\n", o, r);
  o = __builtin_mul_overflow(1000, 1000, &r); printf("%d %d\n", o, r);
  o = __builtin_sub_overflow(-5L, 10L, &lr); printf("%d %ld\n", o, lr);
  o = __builtin_add_overflow(200, 100, &uc); printf("%d %d\n", o, uc);
  if (__builtin_expect(r > 0, 1)) puts("expected");
  char d[6]; __builtin_memcpy(d, "hello", 6); puts(d);
  return __builtin_popcount(7u);
}
