/* Two threads with distinct thread-local values (PLAN.md, milestone 9), with
   C11 <threads.h>: each thread has its own instance of the _Thread_local
   and __thread objects, starting from their initialisers, while an atomic
   counter is shared. lean-verified-c-compiler runs this program once its
   TLS and atomic code paths exist; the interpreter runs one thread, so it
   reports the thread creation as unsupported (tests/interp/run.sh). */
#include <stdatomic.h>
#include <stdio.h>
#include <threads.h>

_Thread_local int tl_count = 10;
__thread long tl_sum;
static _Atomic int shared;
atomic_long total;

static int worker(void *arg) {
  int k = *(int *)arg;
  for (int i = 0; i < k; i++) {
    tl_count++;
    tl_sum += i;
    atomic_fetch_add(&shared, 1);
  }
  atomic_fetch_add_explicit(&total, tl_count * 100 + tl_sum, memory_order_relaxed);
  return tl_count;
}

int main(void) {
  thrd_t t1, t2;
  int a = 3, b = 5, r1 = 0, r2 = 0;
  if (thrd_create(&t1, worker, &a) != thrd_success) return 2;
  if (thrd_join(t1, &r1) != thrd_success) return 3;
  if (thrd_create(&t2, worker, &b) != thrd_success) return 4;
  if (thrd_join(t2, &r2) != thrd_success) return 5;
  printf("%d %d %d %ld %d %ld\n", r1, r2, (int)shared, (long)total, tl_count, tl_sum);
  return 0;
}
