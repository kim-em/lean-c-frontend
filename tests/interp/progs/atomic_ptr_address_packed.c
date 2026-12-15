/* A pointer member of a packed structure is not lock-free, so the GCC
   builtins on it become the compare-exchange loop through libatomic,
   which computes on the address as the `ptrAdd` node does
   (atomic_ptr_address.c): from a null pointer too, and the result
   regains provenance. (Excluded on AArch64, where GCC's code for the
   misaligned access stops with a bus error: tests/aarch64/roundtrip.sh.) */
#include <stdio.h>
#include <stdint.h>

struct __attribute__((packed)) pk { char c; int *p; };

int main(void) {
  int a[4] = {0, 0, 0, 0};
  struct pk k = {1, 0};
  int *r = __atomic_add_fetch(&k.p, 12, __ATOMIC_SEQ_CST);
  printf("%lu %lu\n", (unsigned long)(uintptr_t)r, (unsigned long)(uintptr_t)k.p);
  k.p = a;
  __atomic_fetch_add(&k.p, 3 * sizeof(int), __ATOMIC_SEQ_CST);
  *k.p = 9;
  __atomic_sub_fetch(&k.p, 1000, __ATOMIC_RELAXED);
  __atomic_add_fetch(&k.p, 1000 - sizeof(int), __ATOMIC_RELAXED);
  *k.p = 4;
  printf("%d %d\n", a[3], a[2]);
  return 0;
}
