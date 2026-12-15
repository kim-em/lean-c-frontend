/* An atomic read-modify-write of a pointer object (`atomicRMW` with
   `ptrAdd`) computes on the address, as GCC does, not as pointer
   arithmetic (docs/AST.md, Atomic operations): from a null pointer or out
   of its object it is not undefined, and the result regains provenance
   as an integer converted to a pointer does. The GCC builtins add bytes;
   `+=` and `++` on an `_Atomic` pointer add elements. A pointer member of
   a packed structure is not lock-free, so its builtins become the
   compare-exchange loop, which computes the same way. */
#include <stdio.h>
#include <stdint.h>

struct big { char c[100]; };
struct __attribute__((packed)) pk { char c; int *p; };

int main(void) {
  int *p = 0;
  int *r = __atomic_fetch_add(&p, 3, __ATOMIC_SEQ_CST);
  printf("%d %lu\n", r == 0, (unsigned long)(uintptr_t)p);
  r = __atomic_sub_fetch(&p, 3, __ATOMIC_RELAXED);
  printf("%d %d\n", r == 0, p == 0);

  struct big *b = 0;
  __sync_fetch_and_add(&b, 7);
  printf("%lu\n", (unsigned long)(uintptr_t)b);

  _Atomic(int *) ap = 0;
  ap += 3;
  printf("%lu\n", (unsigned long)(uintptr_t)ap);
  ap++;
  --ap;
  ap -= 1;
  printf("%lu\n", (unsigned long)(uintptr_t)ap);

  /* Out of the array and back: the address lies in `a` again, so the
     pointer designates it. */
  int a[4] = {0, 0, 0, 0};
  int *q = a;
  __atomic_fetch_add(&q, 1000 * sizeof(int), __ATOMIC_SEQ_CST);
  __atomic_fetch_sub(&q, 999 * sizeof(int), __ATOMIC_SEQ_CST);
  *q = 5;
  _Atomic(int *) aq = a;
  aq += 1000;
  aq -= 998;
  *aq = 7;
  printf("%d %d %d\n", a[1], a[2], (int)(q - a));

  /* Not lock-free: the loop, also from null. */
  struct pk k = {1, 0};
  r = __atomic_add_fetch(&k.p, 12, __ATOMIC_SEQ_CST);
  printf("%lu %lu\n", (unsigned long)(uintptr_t)r, (unsigned long)(uintptr_t)k.p);
  k.p = a;
  __atomic_fetch_add(&k.p, 3 * sizeof(int), __ATOMIC_SEQ_CST);
  *k.p = 9;
  printf("%d\n", a[3]);
  return 0;
}
