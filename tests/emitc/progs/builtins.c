/* Supported builtins. */
#include <stdio.h>
int main(void) {
  unsigned u = 0x00f0;
  unsigned long ul = 1UL << 40;
  unsigned long long ull = 3;
  printf("%d %d %d\n", __builtin_clz(u), __builtin_ctz(u), __builtin_popcount(u));
  printf("%d %d %d\n", __builtin_clzl(ul), __builtin_ctzll(ull << 5), __builtin_popcountll(ull));
  printf("%x %x %lx\n", __builtin_bswap16(0x1234), __builtin_bswap32(0x12345678u), __builtin_bswap64(0x0102030405060708UL));
  printf("%g %g\n", __builtin_fabs(-2.5), __builtin_sqrt(16.0));
  char dst[8];
  __builtin_memcpy(dst, "copied!", 8);
  printf("%s\n", dst);
  int r;
  _Bool o1 = __builtin_add_overflow(2147483647, 1, &r);
  printf("%d %d\n", o1, r);
  unsigned char uc;
  _Bool o2 = __builtin_mul_overflow(16, 16, &uc);
  long lr;
  _Bool o3 = __builtin_sub_overflow(5, 7, &lr);
  printf("%d %d %d %ld\n", o2, uc, o3, lr);
  if (__builtin_expect(u == 0, 0)) __builtin_unreachable();
  printf("%d\n", __builtin_constant_p(3 * 4));
  return __builtin_popcount(0xffu);
}
