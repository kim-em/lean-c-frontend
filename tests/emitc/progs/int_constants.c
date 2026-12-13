/* Integer constant typing (C11 6.4.4.1) and character constants. */
#include <stdio.h>
#define T(x) _Generic((x), int: "i", unsigned: "u", long: "l", unsigned long: "ul", long long: "ll", unsigned long long: "ull")
int main(void) {
  printf("%s %s %s %s\n", T(2147483647), T(2147483648), T(0x7fffffff), T(0x80000000));
  printf("%s %s %s %s\n", T(4294967295), T(0xffffffff), T(4294967296), T(0x100000000));
  printf("%s %s %s %s\n", T(9223372036854775807), T(0x8000000000000000), T(1u), T(1ll));
  printf("%s %s %s\n", T(017777777777), T(020000000000), T(1ul));
  printf("%d %d %zu %zu\n", -2147483648 < 0, -0x80000000 < 0, sizeof(2147483648), sizeof('a'));
  printf("%lld %llu %d\n", -9223372036854775807LL - 1, 0xffffffffffffffffULL, '\x80');
  printf("%d %d %d\n", L'a', u'b', (int)U'c');
  return (int)(0x10000000000ULL >> 36);
}
