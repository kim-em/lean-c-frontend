/* expect-floating: free 13:52 */ /* expect-exit: 0 */ /* lean-cfront: -std=c23 */
/* A constexpr object whose initialiser converts a NaN (an operation with
   a free result) is jumped over, so its initialiser never runs; its uses
   are its value all the same (C23 6.6), and reading that value's bytes
   must still report the conversion free: the uses evaluate the
   initialiser (Elab FnCtx.freeConstants), a whole object and a member.
   The constexpr objects with exact initialisers stay forced. */
#include <string.h>
struct S { int a; double d; };
int main(void) {
  goto skip;
  constexpr double k = -__builtin_nan("");
  constexpr double n = (double)(float)__builtin_nan("");
  constexpr struct S s = { 1, (double)(float)__builtin_nan("") };
skip:;
  double d = n, e = s.d, f = k;
  unsigned long long u, v, w;
  memcpy(&u, &d, 8); memcpy(&v, &e, 8); memcpy(&w, &f, 8);
  return (u & 0x7ff8000000000000ull) != 0x7ff8000000000000ull || v != u || s.a != 1 ||
         w != 0xfff8000000000000ull;
}
