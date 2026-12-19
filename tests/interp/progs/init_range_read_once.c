/* A GNU range initialiser's value is evaluated once, at the range's first
   store, and every element gets that value (GCC manual, "Designated
   Inits"), also when it only reads: here it reads the literal it
   initialises, through p, the second time the literal is evaluated (the
   same object: a backward goto in its block, C11 6.5.2.5p16), and the
   store of q[0] does not change what q[1] gets (Codex's review of
   step 4, decision 56). */
#include <stdio.h>
int main(void) {
  int *p = 0, n = 0, *q;
again:
  q = (int[2]){ [0 ... 1] = p ? *p + 1 : 1 };
  if (n++ == 0) { p = q; goto again; }
  int a[3] = { [0] = 4, [1 ... 2] = a[0] + 1 };
  printf("%d %d %d %d\n", q[0], q[1], a[1], a[2]);
  return q[0] * 10 + q[1];
}
