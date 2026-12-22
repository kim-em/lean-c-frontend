/* GNU __alignof__ of an indirection through a cast of a comma expression
   (#447): 1 if the left operand has side effects (a call, an increment,
   an assignment, a volatile read; the outer type's alignment, 2 for
   `short`), and 1 if the right operand is an address constant; otherwise
   the right operand's (`(0, p)` is 8 for `long *p`, as are `(0, p + 1)`
   and `(0, p = q)`). The operands are not evaluated. A statement
   expression as the left operand has side effects for GCC when it has a
   statement besides its value, or such a value (`({ 0; 0; })`, `({ int t
   = 0; t; })`, `({ i++; })`), and as the right operand gives the
   alignment of what its type points to (`(0, ({ &x; }))` is 8); a call of
   a `const` function has none of its own (#447 review). */
#include <stdio.h>
#include <stdlib.h>
long xx[8], *p = xx + 4, *q = xx, x, a[4];
int i;
volatile int vi;
struct S { char c; long l[2]; } s;
int ticks;
int tick(void) { return ++ticks; }
long *fp(void) { return p; }
int cf(void) __attribute__((const));
int cf(void) { return 0; }
int cf1(int) __attribute__((const));
int cf1(int a) { return a; }
#define P(e) printf("%-32s %zu\n", #e, __alignof__(e))
int main(void) {
  P(*(char *)(tick(), p)); P(*(char *)(p++, p)); P(*(char *)(p = q, p)); P(*(char *)(vi, p));
  P(*(short *)(tick(), p)); P(*(char *)(tick(), p = q)); P(*(char *)(tick(), p += 1));
  P(*(char *)(0, (tick(), p))); P(*(char *)((tick(), 0), p)); P(*(char *)(i++, p));
  P(*(char *)(tick(), p + 1)); P(*(char *)((void)tick(), p)); P(*(char *)(tick(), &x));
  P(*(char *)(0, p)); P(*(char *)(i, p)); P(*(char *)(0, fp())); P(*(char *)(i, fp()));
  P(*(char *)(0, p = q)); P(*(char *)(i, p = q)); P(*(char *)(0, p += 1)); P(*(char *)(0, 0, p));
  P(*(char *)(x, p)); P(*(char *)((void)0, p)); P(*(char *)(p, p)); P(*(char *)(*p, p));
  P(*(char *)(0, p + 1)); P(*(char *)(0, p + i)); P(*(char *)(0, 1 + p)); P(*(char *)(0, p - 1));
  P(*(short *)(0, p + 1)); P(*(char *)(0, &a[i] + 1)); P(*(char *)(i, p + 1));
  P(*(char *)(0, &x)); P(*(char *)(0, a)); P(*(char *)(0, a + 1)); P(*(char *)(0, &x + 1));
  P(*(char *)(0, &a[1])); P(*(char *)(0, s.l + 1)); P(*(char *)(0, (char *)p + 1));
  P(*(char *)(0, (char *)p));
  P(*(char *)(0, ({ &x; }))); P(*(char *)(0, ({ (short *)p; }))); P(*(char *)(0, ({ 0; (char *)p; })));
  P(*(char *)({ &x; })); P(*(char *)({ (short *)p; })); P(*(char *)({ p; }));
  P(*(char *)(({ i++; }), p)); P(*(char *)(({ int t = 0; t; }), p)); P(*(char *)(({ 0; 0; }), p));
  P(*(char *)(({ tick(); 0; }), p)); P(*(char *)(({ i; }), p)); P(*(char *)(({ i; ; }), p));
  P(*(char *)(sizeof(i++), p)); P(*(char *)(cf(), (tick(), p))); P(*(char *)(cf1(i++), p));
  P(*(char *)(0, (long *)p + 1)); P(*(char *)((short *)p + 0));
  P(*(char *)(({ 0; }), p)); P(*(char *)(({ ; 0; }), p)); P(*(char *)(({ (void)0; ; }), p));
  P(*(char *)(cf(), p)); P(*(char *)(abs(i), p));
  printf("%d %d %ld\n", ticks, i, (long)(p - xx));
  return 0;
}
