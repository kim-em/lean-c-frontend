/* Bit-fields promote by width (C11 6.3.1.1p2, applied by GCC to every
   integer type): a field narrower than int promotes to int, an unsigned
   field as wide as int to unsigned int, and a wider field keeps its type.
   The promoted type is also the one ++, -- and compound assignment compute
   in. The checker must accept all of it. */
int printf(const char *, ...);
struct w { unsigned a : 3; unsigned long b : 32; long c : 32; unsigned long long d : 40;
           unsigned char e : 8; _Bool f : 1; signed g : 4; };
int main(void) {
  struct w x = { 1, 2, 3, 4, 5, 1, -2 };
  volatile struct w y = { 1, 2, 3, 4, 5, 1, -2 };
  printf("%d %u %d %llu %d %d %d\n", x.a, x.b, x.c, x.d, x.e, x.f, x.g);
  x.a++; ++x.b; x.c--; --x.d; x.e++; x.f++; x.g--;
  x.a += 3; x.b -= 1; x.c *= 2; x.d /= 3; x.e %= 5; x.g |= 1;
  x.a <<= 1; x.b >>= 2; x.d <<= 3; x.e ^= 7;
  y.a += 9; y.g++;
  int s = x.a + x.b + x.c + -x.g + ~x.e;
  return s + (int)x.d + (x.a < x.g) + y.a;
}
