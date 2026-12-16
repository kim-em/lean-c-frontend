/* Operations on objects that are not lock-free (an `_Atomic unsigned
   __int128`, a pointer in a packed structure, a 24-byte structure) with
   operands that have side effects (docs/AST.md, Atomic operations):
   - an order with side effects is evaluated unsequenced with the other
     operands, and a run-time order reaches libatomic;
   - `__atomic_fetch_add` on a pointer adds to its address (from null);
   - the `weak` argument of `__atomic_compare_exchange` is evaluated for a
     16-byte object; for a 24-byte one, GCC does not evaluate it, which the
     frontend does not support when it has side effects (a read is
     evaluated);
   - a `va_arg` order is evaluated once.
   Which element the first one changes depends on the order of evaluation:
   GCC evaluates the operands from the last to the first on x86-64 and from
   the first to the last on AArch64; the expect file has both. */
#include <stdio.h>
#include <stdarg.h>
unsigned __int128 X[2] = {20, 40};
struct __attribute__((packed)) P { char c; int *p; } pk = {0, 0};
struct B { long x, y, z; } b1, b2, b3;
unsigned __int128 E, D;
int i, k;
int at(void) { int r = i; i ^= 1; return r; }
int order(void) { i ^= 1; return __ATOMIC_SEQ_CST; }
int vfetch(int n, ...) {
  va_list ap;
  va_start(ap, n);
  int r = (int)__atomic_fetch_add(&X[0], 0, va_arg(ap, int));
  int s = va_arg(ap, int);
  va_end(ap);
  return r + s;
}
int main(void) {
  i = 0; int r1 = (int)__atomic_fetch_add(&X[at()], 1, order());
  int *o = __atomic_fetch_add(&pk.p, 4, __ATOMIC_RELAXED);
  k = 0; __atomic_compare_exchange(&b1, &b2, &b3, k, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
  int k24 = k;
  k = 0; __atomic_compare_exchange(&X[1], &E, &D, ++k, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
  int mo = __ATOMIC_RELAXED;
  int r3 = (int)__atomic_fetch_add(&X[0], 2, mo);
  int v = vfetch(0, __ATOMIC_SEQ_CST, 100);
  printf("%d %d %d %d | %d %d %d %d | %d %d\n", r1, (int)X[0], (int)X[1], i, o == 0, (int)(long)pk.p, k24, k, r3, v);
  return 0;
}
