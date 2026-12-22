/* Accesses through an object whose `aligned` attribute lowers its alignment
   below its type's (#350) need only the object's alignment, as GCC 14
   accesses it: copying a 64-byte-aligned structure from and to such
   objects is defined (#350 review). */
#include <stdio.h>
struct B { _Alignas(64) char c[64]; };
struct B g __attribute__((aligned(1))) = {{1, 2}};
struct B h __attribute__((aligned(1))) = {{3}};
int main(void) {
  struct B l __attribute__((aligned(1)));
  l = g; h = l;
  printf("%zu %zu %d %d\n", __alignof__(g), __alignof__(l), h.c[0], h.c[1]);
  return 0;
}
