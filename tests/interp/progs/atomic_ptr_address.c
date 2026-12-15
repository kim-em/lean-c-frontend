/* The fetch builtins on a pointer object (`atomicRMW` with `ptrAdd ...
   address`) compute on the address, as GCC does, not as pointer
   arithmetic (docs/AST.md, Atomic operations): from a null pointer or out
   of its object they are not undefined, and the result regains provenance
   as an integer converted to a pointer does. They add bytes, `<stdatomic.h>`'s
   `atomic_fetch_add` included (GCC's maps to `__atomic_fetch_add`). `+=`
   and `++` on an `_Atomic` pointer are pointer arithmetic, by elements
   (undefined out of the object: tests/interp/ub/atomic_ptr_*.c). (The
   compare-exchange loop, for a pointer that is not lock-free, is
   atomic_ptr_address_packed.c.) */
#include <stdatomic.h>
#include <stdio.h>
#include <stdint.h>

struct big { char c[100]; };

int main(void) {
  int *p = 0;
  int *r = __atomic_fetch_add(&p, 3, __ATOMIC_SEQ_CST);
  printf("%d %lu\n", r == 0, (unsigned long)(uintptr_t)p);
  r = __atomic_sub_fetch(&p, 3, __ATOMIC_RELAXED);
  printf("%d %d\n", r == 0, p == 0);

  struct big *b = 0;
  __sync_fetch_and_add(&b, 7);
  printf("%lu\n", (unsigned long)(uintptr_t)b);

  _Atomic(int *) sp = 0;
  atomic_fetch_add(&sp, 5);
  atomic_fetch_sub_explicit(&sp, 1, memory_order_relaxed);
  printf("%lu\n", (unsigned long)(uintptr_t)sp);

  /* Out of the array and back: the address lies in `a` again, so the
     pointer designates it. */
  int a[4] = {0, 0, 0, 0};
  int *q = a;
  __atomic_fetch_add(&q, 1000 * sizeof(int), __ATOMIC_SEQ_CST);
  __atomic_fetch_sub(&q, 999 * sizeof(int), __ATOMIC_SEQ_CST);
  *q = 5;
  _Atomic(int *) aq = a;
  atomic_fetch_add(&aq, 4000);
  atomic_fetch_sub(&aq, 3992);
  *aq = 7;

  /* Pointer arithmetic, in the array. */
  _Atomic(int *) ip = a;
  ip += 3;
  ip--;
  --ip;
  *ip += 1;
  printf("%d %d %d %d\n", a[1], a[2], (int)(q - a), (int)(ip - a));
  return 0;
}
