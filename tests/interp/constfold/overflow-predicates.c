/* constfold-min: 12 8 */
/* The overflow predicates and bit builtins of constant operands, folded
   wherever an integer constant expression is required and in function
   bodies (#110, #104, #121): the third operand of an overflow predicate is
   not evaluated when it has no side effect, whatever it is. */
#include <limits.h>
struct S { int b : 3; unsigned u : 5; } s;
enum {
  E1 = __builtin_add_overflow_p(INT_MAX, 1, __builtin_popcount(3u)),
  E2 = __builtin_sub_overflow_p(0, 1, s.u),
  E3 = __builtin_mul_overflow_p(65536, 65536, 0LL),
};
_Static_assert(__builtin_add_overflow_p(3, 1, s.b), "bit-field width");
int a[__builtin_add_overflow_p(1, 2, (char)0) ? 1 : 2];
static int st = __builtin_mul_overflow_p(1 << 20, 1 << 12, 0);
int f(int *p) {
  switch (*p) {
  case __builtin_sub_overflow_p(INT_MIN, 1, 0): return 1;
  }
  return E1 + E2 + E3 + st + __builtin_add_overflow_p(3, 0, s.b) + __builtin_add_overflow_p(1, 1, *p);
}
int main(void) { int x = 0; return f(&x) != 3; }
