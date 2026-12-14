#include <stdatomic.h>
#include <stdio.h>
extern _Atomic int hits;
extern atomic_long total;
extern _Atomic(unsigned char) small;
int record(int);
int main(void) {
  for (int i = 1; i <= 4; i++) record(i);
  int expected = 4;
  int swapped = atomic_compare_exchange_strong(&hits, &expected, 40);
  small += 10;
  long old = __atomic_exchange_n(&total, 5L, __ATOMIC_SEQ_CST);
  printf("%d %d %ld %ld %u\n", swapped, atomic_load(&hits), old, atomic_load(&total), (unsigned)small);
  return 0;
}
