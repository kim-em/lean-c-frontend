/* Atomic types and every atomic node, and thread-local objects, for the
   JSON round trip: loads, stores, exchanges, read-modify-writes (arith,
   nand, pointer), compare-exchanges, fences, each memory order. */
/* dialects: gnu17 c11 */
#include <stdatomic.h>
struct pair { int a, b; };
_Atomic int ai = 1;
_Atomic(struct pair) ap;
int *_Atomic aptr;
/* An atomic structure that is never completed (size and alignment 0), and
   an _Alignof the checker must refuse on it (tests/json/run.sh). */
struct never;
_Atomic struct never *anp;
unsigned long alg(void) { return _Alignof(_Atomic struct pair); }
_Thread_local int tl = 3;
static __thread long tl2;
extern __thread int tl3 __attribute__((tls_model("initial-exec")));
static unsigned u;
static long l;
int f(void) {
  int x = ai;
  ai = x + 1;
  ai += 2;
  ai <<= 1;
  ai++;
  --ai;
  aptr++;
  aptr -= 1;
  struct pair p = ap;
  ap = p;
  int v = __atomic_load_n(&u, __ATOMIC_CONSUME);
  __atomic_store_n(&u, 5, __ATOMIC_RELEASE);
  v += __atomic_exchange_n(&u, 6, __ATOMIC_ACQ_REL);
  v += __atomic_fetch_nand(&l, 3, __ATOMIC_RELAXED);
  v += __atomic_add_fetch(&l, 4, __ATOMIC_ACQUIRE);
  int *q = __atomic_fetch_add(&aptr, 4, __ATOMIC_SEQ_CST);
  unsigned e = 6;
  v += __atomic_compare_exchange_n(&u, &e, 7, 1, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED);
  struct pair want = p;
  v += atomic_compare_exchange_strong(&ap, &want, p);
  atomic_thread_fence(memory_order_acquire);
  atomic_signal_fence(memory_order_seq_cst);
  tl += (int)tl2 + tl3;
  return v + (q != 0) + tl;
}
