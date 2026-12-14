/* Two threads with distinct thread-local values (PLAN.md, milestone 9),
   with POSIX threads, running at the same time: each thread has its own
   instance of a file-scope __thread object and of a block-scope static
   _Thread_local one, and they meet at an atomic flag, so that both
   instances are live at once. lean-verified-c-compiler runs this program
   once its TLS and atomic code paths exist; the interpreter runs one
   thread, so it reports the thread creation as unsupported
   (tests/interp/run.sh). */
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>

__thread int id = -1;
static atomic_int arrived, compared;
static int *volatile where[2];

static int *counter(void) {
  static _Thread_local int n = 100;
  return &n;
}

/* Wait until `*flag` reaches 2: both threads have got there. */
static void meet(atomic_int *flag) {
  atomic_fetch_add_explicit(flag, 1, memory_order_acq_rel);
  while (atomic_load_explicit(flag, memory_order_acquire) < 2)
    ;
}

static void *worker(void *arg) {
  id = (int)(long)arg;
  *counter() += id;
  where[id - 1] = &id;
  meet(&arrived);
  /* Both threads are running, and neither exits before both have compared
     the addresses: each sees its own values, at its own address. */
  int distinct = where[0] != where[1] && where[id - 1] == &id;
  meet(&compared);
  return (void *)(long)(id * 1000 + *counter() + distinct * 10000);
}

int main(void) {
  pthread_t t[2];
  void *r[2];
  for (long i = 0; i < 2; i++)
    if (pthread_create(&t[i], 0, worker, (void *)(i + 1)) != 0) return 2;
  for (int i = 0; i < 2; i++)
    if (pthread_join(t[i], &r[i]) != 0) return 3;
  printf("%ld %ld %d %d\n", (long)r[0], (long)r[1], id, *counter());
  return 0;
}
