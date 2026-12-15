/* A pointer member of a packed structure is not lock-free (it may be
   misaligned; here it is at offset 8 of an 8-aligned object, so GCC's
   code runs on AArch64 too), so read-modify-writes of it become the
   compare-exchange loop through libatomic. The builtins' loop computes on
   the address, as the `ptrAdd ... address` node does
   (atomic_ptr_address.c): from a null pointer too, and out of the array
   and back. `+=`, `-=` and `++` on it as an `_Atomic` pointer, scaled,
   are pointer arithmetic in the loop as in the node, here in the array
   (out of it: tests/interp/ub/atomic_ptr_loop_out_of_object.c). */
#include <stdio.h>
#include <stdint.h>

struct __attribute__((packed)) pk { long pad; int *p; };
int a[4];
_Alignas(8) struct pk k = {0, 0};

int main(void) {
  int *r = __atomic_add_fetch(&k.p, 12, __ATOMIC_SEQ_CST);
  printf("%lu %lu\n", (unsigned long)(uintptr_t)r, (unsigned long)(uintptr_t)k.p);
  k.p = a;
  __atomic_fetch_add(&k.p, 3 * sizeof(int), __ATOMIC_SEQ_CST);
  *k.p = 9;
  __atomic_sub_fetch(&k.p, 1000, __ATOMIC_RELAXED);
  __atomic_add_fetch(&k.p, 1000 - sizeof(int), __ATOMIC_RELAXED);
  *k.p = 4;
  k.p = a;
  r = (*(_Atomic(int *) *)&k.p += 2);
  int *old = (*(_Atomic(int *) *)&k.p)++;
  (*(_Atomic(int *) *)&k.p) -= 2;
  *k.p += 10;
  printf("%d %d %d %d %d\n", a[3], a[2], a[1], (int)(r - a), (int)(old - a));
  return 0;
}
