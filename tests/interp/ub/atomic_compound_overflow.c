/* expect-ub: signed-overflow */
/* Compound assignment to an _Atomic int computes in int (C11 6.5.16.2p3),
   so overflow is undefined; atomic_fetch_add would wrap (7.17.7.5p3). */
#include <limits.h>
#include <stdatomic.h>
static _Atomic int x = INT_MAX;
int main(void) {
  atomic_int w = INT_MAX;
  atomic_fetch_add(&w, 1);
  x += 1;
  return 0;
}
