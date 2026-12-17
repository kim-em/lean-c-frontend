/* #163, for objects that are not lock-free (members of a packed structure):
   as for a lock-free object (atomic_sync_val_cas_provenance.c),
   __sync_val_compare_and_swap returns the object's old value, also when
   the exchange happens, not the expected operand: m[0] + 1 and &m[1][0]
   have the same address and compare equal, but only the second may be
   dereferenced (C11 6.5.6p8), and it is the one returned. The desired
   values differ from the old ones, so that an exchange that does not
   happen is seen. The structure is packed, so its members are not
   lock-free for the frontend, but the object is aligned, so that the
   members are too and the hardware's compare-and-swap does not fault on
   them (AArch64). The operands are each evaluated once. */
#include <stdio.h>
int m[2][1] = {{1}, {2}};
int other = 7;
struct __attribute__((packed)) s { int *q; long l; } s __attribute__((aligned(8))) = {0, 5};
int n;
int *next(void) { n++; return &m[1][0]; }
int main(void) {
  s.q = &m[1][0];
  int *r = __sync_val_compare_and_swap(&s.q, m[0] + 1, &other);
  int swapped = s.q == &other;
  printf("%d %d\n", *r, swapped);
  int *f = __sync_val_compare_and_swap(&s.q, &m[0][0], &m[0][0]);
  printf("%d %d\n", *f, s.q == &other);
  s.q = &m[1][0];
  int *g = __sync_val_compare_and_swap(&s.q, next(), &m[0][0]);
  printf("%d %d %d\n", *g, s.q == &m[0][0], n);
  long a = __sync_val_compare_and_swap(&s.l, 5, 6);
  long b = __sync_val_compare_and_swap(&s.l, 5, 7);
  printf("%ld %ld %ld\n", a, b, s.l);
  return 0;
}
