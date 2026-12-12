/* lean-cfront: -std=c23 */
/* constexpr objects (C23 6.7.1) and named constants in constant
   expressions (6.6p7). */
constexpr int n = 4;
int a[n];
static constexpr long big = 1L << 40;
constexpr double half = 0.5;
constexpr float exact = 16777216;
constexpr unsigned char uc = 255;
constexpr bool yes = 1;
constexpr int *null = nullptr;
constexpr int *zero = 0;
constexpr char str[] = "abc";
struct P { int x, y; double w; };
constexpr struct P origin = { .y = 3 };
int b[origin.y + origin.x];
_Static_assert(n * 2 == 8);
_Static_assert(origin.x == 0 && origin.y == 3);
union U { int i; float f; };
constexpr union U u = { 7 };
int c[u.i];
enum E : unsigned char { A = n, B };
constexpr enum E e = B;
int d[e];
constexpr int arr[3] = { 1, 2, 3 };
double scaled = half * 4;
long copy = big;
const int *addr = &n;
int f(int k) {
  constexpr int local = 10;
  static constexpr int slocal = local + 1;
  register constexpr int reg = 2;
  int v[local];
  switch (k) {
  case local: return slocal;
  case n: return reg;
  }
  return (int)sizeof v + arr[k & 1];
}
