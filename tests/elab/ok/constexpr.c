/* lean-cfront: -std=c23 */
/* needs: gcc13 */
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
/* Named null pointers, of objects and members (6.6p7). */
constexpr int *np = 0;
constexpr int *nq = np;
struct PM { int *m; };
constexpr struct PM pm = {0};
constexpr int *nr = pm.m;
/* An explicit cast is part of the integer constant expression; the
   conversion of the initialisation is not. */
constexpr int from_cast = (int)1.0;
constexpr int from_cast_trunc = (int)1.5;
constexpr bool bool_cast = (bool)0.0;
static_assert(from_cast == 1 && from_cast_trunc == 1 && !bool_cast);
/* Bit-field members: checked against their width, and named constants. */
struct BF { unsigned b : 3; int c : 2; };
constexpr struct BF bf = {7, -2};
static_assert(bf.b == 7 && bf.c == -2);
/* Infinities and NaNs convert exactly to themselves. */
constexpr float finf = __builtin_inf();
constexpr double dnan = (double)__builtin_nanf("");
_Bool from_nullptr = nullptr;
