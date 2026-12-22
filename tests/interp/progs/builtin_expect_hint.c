/* __builtin_expect (e, c) evaluates its hint c and e, with a call's
   sequence points, unless GCC folds e to a constant, when it drops the hint
   (#400; GCC 14 and 15 as a black box, -O0 to -O3): c first, then e, on
   x86-64, and e first, then c, on AArch64 (#538), where this runs too
   (tests/aarch64/roundtrip.sh). A hint that writes an automatic object of
   the value, which GCC for AArch64 reads before or after the hint, is in
   builtin_expect_hint_locals.c. */
#include <stdio.h>
long k, j = 7, hint, order[4];
int n;
volatile long vj = 7;
struct S { long m; } s = { 4 };
long arr[3] = { 1, 2, 3 }, *pj = &j;
long v(void) { return 1; }
long mark(long x) { order[n++] = x; return x; }
long (*fp)(void) = v;
/* A value whose side effect a constant leaves unevaluated stays a constant
   (Codex review). */
long folded = __builtin_expect(0 && k++, 0);
int main(void) {
  /* The issue's case: the hint's side effect happens. */
  long r = __builtin_expect(v(), (hint = 1, 1L));
  printf("%ld %ld\n", hint, r);
  /* The hint first, then the value (a call whose arguments GCC cannot
     fold: with constant arguments, one of GCC's built-in functions would
     be folded, abs (-3), and such a call is refused). */
  long one = 1, two = 2;
  r = __builtin_expect(mark(two), mark(one));
  printf("%ld %ld %ld\n", order[0], order[1], r);
  /* The call boundary: defined, as with a call. */
  long x = 1;
  x = __builtin_expect(x++, 1L);
  printf("%ld\n", x);
  x = 1;
  x = __builtin_expect(x++, k++);
  printf("%ld %ld\n", x, k);
  r = __builtin_expect(j++, j++);
  printf("%ld %ld\n", r, j);
  /* A constant value: GCC folds the call and drops the hint. */
  k = 0;
  r = __builtin_expect(1, k++);
  r += __builtin_expect(sizeof (int), k++);
  r += __builtin_expect(1 + 1, (k = 5, 1L));
  printf("%ld %ld\n", r, k);
  /* Values GCC does not fold: reads, assignments, calls, conversions. */
  k = 0;
  j = 7;
  r = __builtin_expect(j, k++);
  r += __builtin_expect(vj, k++);
  r += __builtin_expect(s.m, k++);
  r += __builtin_expect(arr[1], k++);
  r += __builtin_expect(*pj, k++);
  r += __builtin_expect((char)j, k++);
  r += __builtin_expect(-j, k++);
  r += __builtin_expect(~j, k++);
  r += __builtin_expect(!j, k++);
  r += __builtin_expect(fp(), k++);
  r += __builtin_expect((long){2}, k++);
  r += __builtin_expect((j, x), k++);
  printf("%ld %ld\n", r, k);
  x = 2;
  r = __builtin_expect(x = 5, k++) + x;
  printf("%ld %ld\n", r, k);
  /* A hint without side effects is not evaluated; a volatile read is one. */
  r = __builtin_expect(j, vj);
  r += __builtin_expect(x, j);
  printf("%ld\n", r);
  /* sizeof reads the bound of the dead arm's array of pointers only, not
     that of what they point to (Codex review): n is not incremented. */
  int m = 2, nn = 3;
  int (*pa[m])[nn];
  printf("%d %d\n", (int)sizeof *(0 ? (int (* (*)[])[++nn])0 : &pa), nn);
  /* Automatic objects of the value, which the hint does not write: GCC for
     AArch64 reads them at the call, after the hint, which is the same here
     (#538, Codex review). */
  long w = 7;
  r = __builtin_expect(w, k++) + __builtin_expect((unsigned long)w, k++) + __builtin_expect(++w, k++);
  printf("%ld %ld %ld\n", r, w, k);
  /* In a condition. */
  k = 0;
  if (__builtin_expect(v(), k++)) k += 10;
  printf("%ld\n", k);
  return (int)(hint + x + folded);
}
