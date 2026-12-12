/* The usual arithmetic conversions across ranks and signedness. */
#include <stdio.h>
#define T(x) _Generic((x), int: "i", unsigned: "u", long: "l", unsigned long: "ul", long long: "ll", \
  unsigned long long: "ull", float: "f", double: "d", default: "?")
int unproto();
int unproto(a) double a; { return (int)(a * 2); }
int main(void) {
  unsigned u = 1; long l = -1; unsigned long ul = 2; long long ll = -3; unsigned short us = 65535;
  unsigned char uc = 1; char c = -1; float f = 1;
  printf("%s %s %s %s\n", T(u + l), T(ul + ll), T(u + ll), T(us * us));
  printf("%s %s %s %s %s\n", T(uc << 2L), T(~uc), T(c + u), T(f + l), T(1 ? 1u : -1));
  printf("%d %d %d %d\n", u < l, ul > ll, (unsigned short)65535 * (unsigned short)2, ~uc);
  printf("%ld %u %lld\n", u + l, (1 ? 1u : -1), ul + ll);
  printf("%d %d %d %d\n", -7 / 3, -7 % 3, 7 / -3, 7 % -3);
  printf("%d %d\n", unproto(1.25f), unproto(3.0));
  int (*fp)() = unproto;
  printf("%d\n", fp(0.5));
  signed char sc = -128;
  printf("%d %d %d\n", sc / -1, (unsigned char)sc >> 1, sc >> 1);
  return (int)(u + l + 1);
}
