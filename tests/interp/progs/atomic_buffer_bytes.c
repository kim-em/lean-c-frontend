/* The generic builtins copy the bytes of their buffers (the `buffer` forms
   of the atomic nodes, #154): copying an uninitialised buffer is defined,
   where reading it as an int would not be, and copies it whole, as GCC
   does. */
#include <stdio.h>
#include <string.h>
int x = 7, y = 7;
struct pair { int a, b; };
int main(void) {
  int v, r, e = 7;
  __atomic_store(&x, &v, __ATOMIC_SEQ_CST);
  __atomic_exchange(&x, &v, &r, __ATOMIC_SEQ_CST);
  __atomic_load(&x, &r, __ATOMIC_SEQ_CST);
  __atomic_compare_exchange(&y, &e, &v, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
  int w = 3;
  __atomic_store(&x, &w, __ATOMIC_SEQ_CST);
  __atomic_load(&x, &r, __ATOMIC_SEQ_CST);
  printf("%d\n", r);
  unsigned char raw[4] = {1, 2, 3, 4};
  memcpy(&w, raw, 4);
  __atomic_exchange(&x, &w, &r, __ATOMIC_RELAXED);
  unsigned char out[4];
  __atomic_load(&x, &v, __ATOMIC_ACQUIRE);
  memcpy(out, &v, 4);
  printf("%d %d %d %d %d\n", r, out[0], out[1], out[2], out[3]);
  return 0;
}
