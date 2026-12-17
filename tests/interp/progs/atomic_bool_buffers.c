/* The generic builtins on `_Bool` objects copy the buffers' bytes, as GCC
   does (#154): a byte 2 stored into a `_Bool` through an `unsigned char`
   lvalue is copied by `__atomic_load`, `__atomic_store`,
   `__atomic_exchange` and `__atomic_compare_exchange`, where a typed
   `_Bool` access would read no value (C11 6.2.6.1p5). */
#include <stdio.h>
_Bool x, out, in, old, des;
int main(void) {
  *(unsigned char *)&x = 2;
  __atomic_load(&x, &out, __ATOMIC_RELAXED);
  printf("%d\n", *(unsigned char *)&out);
  *(unsigned char *)&in = 3;
  __atomic_store(&x, &in, __ATOMIC_SEQ_CST);
  printf("%d\n", *(unsigned char *)&x);
  *(unsigned char *)&in = 4;
  __atomic_exchange(&x, &in, &old, __ATOMIC_SEQ_CST);
  printf("%d %d\n", *(unsigned char *)&x, *(unsigned char *)&old);
  *(unsigned char *)&old = 4;
  *(unsigned char *)&des = 5;
  int r = __atomic_compare_exchange(&x, &old, &des, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
  printf("%d %d\n", r, *(unsigned char *)&x);
  return 0;
}
