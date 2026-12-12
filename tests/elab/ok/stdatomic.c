/* lean-cfront: -std=c11 */
/* <stdatomic.h> (C11 7.17) in an ISO dialect: the atomic types, and the
   generic functions, which GCC's header defines through the __atomic
   builtins, __auto_type and statement expressions under __extension__. */
#include <stdatomic.h>
#include <stdbool.h>

atomic_int counter = ATOMIC_VAR_INIT(0);
atomic_flag flag = ATOMIC_FLAG_INIT;
atomic_uintptr_t up;
_Atomic(struct pair { long a, b; }) pr;

int use(void) {
  atomic_init(&counter, 1);
  atomic_fetch_add(&counter, 1);
  atomic_fetch_sub_explicit(&counter, 1, memory_order_relaxed);
  atomic_fetch_or(&counter, 4);
  atomic_fetch_and_explicit(&counter, 7, memory_order_acq_rel);
  atomic_fetch_xor(&counter, 1);
  int v = atomic_load(&counter);
  v += atomic_load_explicit(&counter, memory_order_acquire);
  atomic_store_explicit(&counter, v, memory_order_release);
  int e = 0;
  bool ok = atomic_compare_exchange_strong(&counter, &e, 5);
  ok |= atomic_compare_exchange_weak_explicit(&counter, &e, 6, memory_order_acq_rel,
                                              memory_order_acquire);
  v = atomic_exchange(&counter, 7);
  while (atomic_flag_test_and_set_explicit(&flag, memory_order_acquire))
    ;
  atomic_flag_clear(&flag);
  atomic_thread_fence(memory_order_seq_cst);
  atomic_signal_fence(memory_order_release);
  struct pair p = atomic_load(&pr);
  atomic_store(&pr, p);
  p = atomic_exchange(&pr, p);
  ok |= atomic_compare_exchange_strong(&pr, &p, p);
  int k = kill_dependency(v);
  atomic_fetch_add(&up, 8);
  return v + ok + k + atomic_is_lock_free(&counter) + atomic_is_lock_free(&pr) +
    (ATOMIC_INT_LOCK_FREE == 2);
}
