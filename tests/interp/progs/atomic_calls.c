/* Atomic read-modify-writes in calls that are indeterminately sequenced
   (C11 6.5.2.2p10): each call's operations are indivisible, and the
   interpreter finds both orders of the two calls. */
#include <stdatomic.h>
#include <stdio.h>
static atomic_int counter = 1;
static _Thread_local int calls;
static int bump(int k) {
  calls++;
  return atomic_fetch_add_explicit(&counter, k, memory_order_relaxed) * 10 + k;
}
static int sub(int x, int y) { return x - y; }
int main(void) {
  int r = sub(bump(1), bump(2));
  printf("%d %d %d\n", r, counter, calls);
  return 0;
}
