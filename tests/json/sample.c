/* A program that uses most node kinds of the elaborated AST, for the JSON
   encoding tests (tests/json/run.sh). */
struct s { int a; unsigned b : 3; char c[4]; double d; struct s *next; };
union u { int i; float f; };
enum e { A = -1, B = 4000000000 };
typedef unsigned long size_type;
static const struct s gs = { 1, 2, "ab", 0.1, 0 };
union u gu = { .i = 3 };
unsigned long long big = 18446744073709551615ull;
long long neg = -9223372036854775807LL - 1;
float fl = 1.5f;
double dbl = -2.25;
double _Complex cz = 1.5 + 2.0i;
const char *ps = "hi" + 1;
const char wide[] = "é\"\\\n";
int arr[3] = { [2] = 7 };
int *pa = &arr[1];
extern int ext __attribute__((weak));
static inline int sq(int v) { return v * v; }
int f(int x, ...) {
  __builtin_va_list ap;
  __builtin_va_start(ap, x);
  int y = __builtin_va_arg(ap, int);
  __builtin_va_end(ap);
  static int counter;
  size_type n = sizeof(struct s);
  struct s loc = { .a = x, .b = 1 };
  int *p = &loc.a;
  double half = x * 0.5;
  float third = 1.0f / 3;
  p += 2; p--; ++y; y *= 3; loc.b = 5; loc.d += half;
  int z = (x > 0 && y < 3) || !x ? x << 2 : -x;
  switch (x) { case 1 ... 3: z++; break; case 4: z = (int)(p - &y); default: ; }
  for (int i = 0; i < 3; i++) { if (i) continue; else z ^= i; }
  while (z) z >>= 1;
  do { z = ({ int t = z; t + 1; }); } while (0);
  goto end;
end:
  z += (int)n + __builtin_popcount(3u) + *(int[]){1, 2} + sq(z) + (int)third;
  return z + counter + (int)fl + (int)loc.d + B;
}
