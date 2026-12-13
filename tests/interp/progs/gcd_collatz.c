/* Number-theoretic loops with 64-bit arithmetic. */
#include <stdio.h>
static unsigned long gcd(unsigned long a, unsigned long b) { while (b) { unsigned long t = a % b; a = b; b = t; } return a; }
static int collatz(unsigned long long n) { int s = 0; while (n != 1) { n = n % 2 ? 3 * n + 1 : n / 2; s++; } return s; }
static unsigned long long powmod(unsigned long long b, unsigned long long e, unsigned long long m) {
  unsigned long long r = 1; b %= m; while (e) { if (e & 1) r = r * b % m; b = b * b % m; e >>= 1; } return r;
}
int main(void) {
  printf("%lu %lu\n", gcd(1071, 462), gcd(1UL << 40, 6UL << 20));
  int best = 0, arg = 0; for (int i = 1; i < 1000; i++) { int c = collatz(i); if (c > best) { best = c; arg = i; } }
  printf("%d %d\n", arg, best);
  printf("%llu\n", powmod(2, 1000, 1000000007ULL));
  unsigned long long f = 1; for (int i = 1; i <= 25; i++) f *= i; printf("%llu\n", f);
  return 0;
}
