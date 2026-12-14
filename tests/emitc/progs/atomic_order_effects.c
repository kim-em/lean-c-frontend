/* Memory orders computed at run time with side effects, of the
   read-modify-write, flag and fence operations: the order is evaluated
   (before the operation's other operands, as GCC evaluates it) and the
   operation is sequentially consistent. The pointer operand of the
   lock-free queries is not evaluated. The pointer and value operands
   are unsequenced (C11 6.5.2.2p10), so the trace has two results. */
#include <stdio.h>
#include <stdatomic.h>
int x[4]; char flags[2]; int i; int *p = x; int trace[32]; int nt;
int t(int v) { trace[nt++] = v; return v; }
int main(void) {
  int r = __atomic_fetch_add(p + t(1), t(2), t(3) + 2);
  __atomic_thread_fence(t(4) + 1);
  __atomic_signal_fence(t(5));
  _Bool b = __atomic_test_and_set(flags + t(6) % 2, t(7));
  __atomic_clear(flags + t(8) % 2, t(9) * 0);
  r += __atomic_add_fetch(&x[t(10) % 2], 1, (i++, 5));
  r += atomic_fetch_or_explicit((_Atomic int *)&x[2], 6, i++ ? memory_order_acquire : memory_order_relaxed);
  int e = 0;
  _Bool c = __atomic_compare_exchange_n(&x[3], &e, 8, i++, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
  atomic_thread_fence(t(11) - 6);
  atomic_signal_fence(i++);
  /* Constants: the pointer is not evaluated, as in GCC. */
  int lf = __atomic_always_lock_free(4, p++) + __atomic_is_lock_free(4, p++);
  printf("%d %d\n", lf, (int)(p - x));
  for (int j = 0; j < nt; j++) printf("%d ", trace[j]);
  printf("| %d %d %d %d %d %d %d %d %d %d\n", r, b, c, i, x[0], x[1], x[2], x[3], flags[0], flags[1]);
  return 0;
}
