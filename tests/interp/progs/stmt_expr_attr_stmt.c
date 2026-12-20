/* needs-gcc: 13 emitc-needs-gcc: 13 */
/* A null statement with a `fallthrough` or GNU `assume` attribute is a
   statement of its own in GCC 14 (#457): after the value of a statement
   expression it ends it, as an expression statement of type `void`
   would, so the statement expression is `void` (`({ 1L;
   __attribute__((fallthrough)); })` has size 1), also before null
   statements, static assertions and declarations that make no statement.
   An attribute statement whose attributes GCC ignores (`__attribute__(())`,
   `hot`, `unused`) is a null statement, after which the value is the
   value. An evaluated `fallthrough` must precede a case label (GCC:
   "invalid use of attribute 'fallthrough'"). */
#include <stdio.h>
static int calls;
static long g(int v) { calls = calls * 10 + v; return v; }
#define S(e) printf("%-60s %d\n", #e, (int)sizeof (e))
int main(void) {
  S(({ 1L; __attribute__((fallthrough)); }));
  S(({ 1L; __attribute__((__fallthrough__)); }));
  S(({ 1L; __attribute__((unused, fallthrough)); }));
  S(({ 1L; __attribute__((fallthrough, unused)); }));
  S(({ 1L; __attribute__((assume(1))); }));
  S(({ 1L; __attribute__((__assume__(calls++))); }));
  S(({ 1L; __attribute__((fallthrough)); ; }));
  S(({ 1L; __attribute__((fallthrough)); _Static_assert(1, ""); }));
  S(({ 1L; __attribute__((fallthrough)); typedef int T; }));
  S(({ 1L; __attribute__((fallthrough)); extern int e; }));
  S(({ 1L; typedef int T2; __attribute__((fallthrough)); }));
  S(({ 1L; ; __attribute__((fallthrough)); }));
  S(({ 1L; __attribute__((fallthrough)) __attribute__((fallthrough)); }));
  S(({ L1: __attribute__((fallthrough)); }));
  S(({ 1L; L2: __attribute__((fallthrough)); }));
  S(({ __attribute__((fallthrough)); 1L; }));
  /* Ignored attributes: a null statement. */
  S(({ 1L; __attribute__(()); }));
  S(({ 1L; __attribute__((hot)); }));
  S(({ 1L; __attribute__((unused)); }));
  S(({ 1L; ; }));
  /* Evaluated: the expressions are statements, in order; `assume` does not
     evaluate its operand. */
  int i = 0, n = 0;
  for (int k = 0; k < 2; k++)
    switch (k) {
    case 0: ({ g(1); __attribute__((fallthrough)); });
    case 1: ({ g(2); __attribute__((assume(n++ == 0))); typedef int T3; }); break;
    }
  ({ i += 5; __attribute__((assume(i == 5))); });
  /* A labelled expression, or one before a pragma, then the attribute
     statement: `void` as well, and `--emit=c` keeps it so. */
  ({ L3: g(3); __attribute__((assume(1))); });
  ({ g(4); _Pragma("GCC diagnostic push") __attribute__((assume(1))); });
  _Pragma("GCC diagnostic pop")
  S(({ L4: 1L; __attribute__((assume(1))); }));
  __typeof__(({ 1L; __attribute__((fallthrough)); })) *vp = &i;
  long x = 1;
  ({ x; __attribute__((hot)); }) = 3;
  printf("calls=%d i=%d n=%d x=%ld %d\n", calls, i, n, x, vp == (void *)&i);
  return 0;
}
