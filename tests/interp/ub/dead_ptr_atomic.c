/* expect-ub: dead-object */
/* An atomic load of a pointer object holding a pointer to a dead object. */
#include <stdatomic.h>
int main(void) {
  int *_Atomic p;
  { int x = 1; atomic_store(&p, &x); }
  return atomic_load(&p) != 0;
}
