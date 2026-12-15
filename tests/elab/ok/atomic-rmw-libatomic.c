/* Read-modify-writes of objects that are not lock-free, as
   compare-exchange loops through libatomic, and memory orders with side
   effects, evaluated before the operation (milestone 9). */
__extension__ typedef unsigned __int128 u128;
_Atomic u128 x;
struct __attribute__((packed)) p { char c; int i; int *q; } s;
int order(void);
u128 f(u128 v, struct p *ps) {
  x++;
  --x;
  x *= v;
  x <<= 2;
  u128 a = __atomic_fetch_add(&x, v, __ATOMIC_ACQ_REL);
  a += __atomic_nand_fetch(&x, 1, __ATOMIC_RELEASE);
  a += __sync_fetch_and_sub(&x, 3);
  a += __sync_val_compare_and_swap(&x, a, 0);
  a += __sync_lock_test_and_set(&x, 1);
  __sync_lock_release(&x);
  __atomic_fetch_or(&ps->i, 4, __ATOMIC_SEQ_CST);
  __atomic_add_fetch(&s.q, sizeof(int), order());
  __atomic_thread_fence(order());
  __atomic_signal_fence(order());
  int e = 0;
  __atomic_compare_exchange_n(&ps->i, &e, 1, order(), __ATOMIC_SEQ_CST, __ATOMIC_RELAXED);
  return a + __atomic_test_and_set(&s.c, order());
}
