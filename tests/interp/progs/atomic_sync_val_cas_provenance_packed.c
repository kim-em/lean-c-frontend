/* #163, for objects that are not lock-free (members of a packed structure,
   which may be misaligned): as for a lock-free object
   (atomic_sync_val_cas_provenance.c), __sync_val_compare_and_swap returns
   the object's old value, also when the exchange happens, not the expected
   operand: m[0] + 1 and &m[1][0] have the same address and compare equal,
   but only the second may be dereferenced (C11 6.5.6p8), and it is the one
   returned. The operands are each evaluated once. */
#include <stdio.h>
int m[2][1] = {{1}, {2}};
struct __attribute__((packed)) s { char c; int *q; long l; } s = {0, 0, 5};
int n;
int *next(void) { n++; return &m[1][0]; }
int main(void) {
  s.q = &m[1][0];
  int *r = __sync_val_compare_and_swap(&s.q, m[0] + 1, &m[1][0]);
  int *f = __sync_val_compare_and_swap(&s.q, &m[0][0], &m[0][0]);
  int *g = __sync_val_compare_and_swap(&s.q, next(), next());
  long a = __sync_val_compare_and_swap(&s.l, 5, 6);
  long b = __sync_val_compare_and_swap(&s.l, 5, 7);
  printf("%d %d %d %d %d %ld %ld %ld\n", *r, *f, *g, s.q == &m[1][0], n, a, b, s.l);
  return 0;
}
