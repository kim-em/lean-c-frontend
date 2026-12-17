/* A compare-exchange compares machine bytes, as `memcmp` does, whatever
   their provenance: a `uintptr_t` converted from a pointer equals one
   whose bytes were copied from the pointer, for the generic builtin (which
   copies bytes) and for `_n` alike; the bytes stored keep the pointer's
   provenance (docs/AST.md, *Atomic operations*). */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
int obj = 7;
uintptr_t x, e, d;
int main(void) {
  int *p = &obj;
  x = (uintptr_t)p;
  memcpy(&e, &p, sizeof p);
  memcpy(&d, &p, sizeof p);
  int r1 = __atomic_compare_exchange(&x, &e, &d, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
  int *q;
  memcpy(&q, &x, sizeof q);
  memcpy(&e, &p, sizeof p);
  int r2 = __atomic_compare_exchange_n(&x, &e, (uintptr_t)p, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
  printf("%d %d %d\n", r1, r2, *q);
  return 0;
}
