/* Objects the program never reads: the round trip must keep them, and their
   initialisers, although running the program cannot tell (the harness's
   mutation self-tests delete and change them). */
#include <stdio.h>
static int unused_table[3] = { 1, 2, 3 };
int unobserved = 42;
static const char *unused_name = "never printed";
/* A bit-field whose position only its attribute gives (bit 8, not 1). */
struct Q { unsigned a : 1; unsigned b : 1 __attribute__((aligned(1))); };
struct Q *unseen_q;
/* A function nothing calls: only the comparison of normalised bodies sees
   a change to it. */
int never_called(int x) { int y = x * 3; return y - 1; }
/* Nor these: a string initialiser (the output copies all 4 bytes), a
   local of variably modified type whose bound has a side effect, and an
   asm statement whose template mentions __lcf_kw_ only in a comment. */
char never_copied(void) { char a[4] = "abc"; return a[3]; }
int hits;
int never_bound(int n, int (*p)[n]) { int (*q)[(++hits, n)] = p; return q[0][0]; }
int never_asm(int x) { __asm__ volatile("/* helper %0 */" : "+r"(x)); return x; }
int main(void) {
  printf("hello\n");
  return 0;
}
