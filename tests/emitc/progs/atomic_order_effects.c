/* Memory orders and `weak` arguments computed at run time with side
   effects, on lock-free objects: they are evaluated, unsequenced with the
   other operands (as a call's arguments, C11 6.5.2.2p10), and the operation
   is sequentially consistent (strong). In the first and the last
   operation, the operand that selects the object and the order (or the
   expected value) both toggle `i`, so the object changed depends on the
   order of evaluation: GCC evaluates a builtin's operands from the last to
   the first on x86-64 and from the first to the last on AArch64; the
   expect file has the four results C allows, GCC's among them. The others
   count their side effects in `n`. The expected value of
   `__sync_val_compare_and_swap` is an operand like the others. A `va_arg`
   order is
   evaluated once. The pointer operand of `__atomic_always_lock_free` is
   not evaluated; that of `__atomic_is_lock_free` is where GCC evaluates
   it, for a comma expression, and not for `p++` (#147). */
#include <stdio.h>
#include <stdarg.h>
#include <stdatomic.h>
int a[2] = {20, 40}; char fl[2]; int i; int *p = a;
int at(void) { int r = i; i ^= 1; return r; }
int n;
int order(void) { i ^= 1; return __ATOMIC_SEQ_CST; }
int order2(void) { n++; return __ATOMIC_SEQ_CST; }
int weak(void) { n += 10; return 1; }
int expv(void) { i ^= 1; return 20; }
int vfetch(int n, ...) {
  va_list ap;
  va_start(ap, n);
  int r = __atomic_fetch_add(&a[0], 0, va_arg(ap, int));
  int s = va_arg(ap, int);
  va_end(ap);
  return r + s;
}
int main(void) {
  i = 0; int r1 = __atomic_fetch_add(&a[at()], 1, order());
  int r2 = atomic_fetch_or_explicit((_Atomic int *)&a[1], 2, order2());
  int e = a[1];
  _Bool c = __atomic_compare_exchange_n(&a[1], &e, 7, weak(), __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
  _Bool t = __atomic_test_and_set(&fl[1], order2());
  __atomic_clear(&fl[1], order2() * 0);
  int b[2] = {20, 20};
  i = 0; int r3 = __sync_val_compare_and_swap(&b[at()], expv(), 11);
  int v = vfetch(0, 5, 100);
  int lf = __atomic_always_lock_free(4, p++) + __atomic_is_lock_free(4, p++);
  lf += __atomic_is_lock_free(4, (p++, p));
  printf("%d %d %d %d %d | %d %d %d %d | %d %d %d %d | %d %d\n", r1, r2, c, t, n, a[0], a[1], fl[0], fl[1],
    r3, b[0], b[1], i, v, lf + (int)(p - a));
  return 0;
}
