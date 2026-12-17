/* Comma expressions as operands of the atomic builtins: --emit=c keeps
   each one in parentheses, as one argument (review of #163). */
#include <stdio.h>
int x, y, z, a, b, c;
long l;
int main(void) {
  int r = __sync_val_compare_and_swap(&x, (a = 4, 0), (b = 3, 7));
  __atomic_store_n(&y, (c++, 2), __ATOMIC_SEQ_CST);
  int s = __atomic_exchange_n(&y, (c++, 3), __ATOMIC_SEQ_CST);
  __atomic_fetch_add(&z, (c++, 5), __ATOMIC_RELAXED);
  int t = __atomic_load_n((c++, &z), __ATOMIC_ACQUIRE);
  int e = 5;
  _Bool ok = __atomic_compare_exchange_n(&z, &e, (c++, 6), 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
  long m = __sync_fetch_and_add(&l, (c++, 9L));
  printf("%d %d %d %d %d %d %d %d %ld %ld %d %d %d\n", r, x, y, s, z, t, ok, e, m, l, a, b, c);
  return 0;
}
