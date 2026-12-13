/* Integer constant expressions in function bodies (constant-folding test). */
#include <stdio.h>
enum { A = 3, B = A * 7, C = (B << 2) | 1 };
int main(void) {
  int x = (1 << 4) + 3 * 7 / 2 - (10 % 3);
  unsigned u = ~0u >> 3;
  long l = -9223372036854775807L - 1 + 5;
  unsigned long ul = (unsigned long)-1 / 3;
  int c = (A < B) + (B >= C) * 10 + (A == 3 && C != 0) * 100 + (0 || A) * 1000;
  int t = A > 2 ? B : C;
  short s = (short)70000;
  unsigned char uc = (unsigned char)-1;
  long long ll = 1LL << 62;
  int neg = -2147483647 - 1;
  int sh = -16 >> 2;
  unsigned m = 0xdeadbeefu ^ 0x12345678u;
  int big = (int)4000000000u;
  _Bool bb = (_Bool)42;
  int ch = 'a' + 1;
  int fc = (int)3.75;
  printf("%d %u %ld %lu %d %d %d %d %lld %d %d %x %d %d %d %d\n", x, u, l, ul, c, t, s, uc, ll, neg, sh, m, big, bb, ch, fc);
  printf("%d %d %d\n", A, B, C);
  printf("%d\n", (int)sizeof(int[3][5]) + (int)_Alignof(double));
  return (15 & ~3) | (1 ? 0 : 1);
}
