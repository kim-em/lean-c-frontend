/* The GCC __atomic and __sync builtins on plain objects: the _n forms, the
   generic forms through buffers, and the read-modify-write builtins. */
#include <stdio.h>
/* Aligned to its size, so that it is lock-free. */
struct two { short x, y; } __attribute__((aligned(4)));
static unsigned u = 3;
static long l = -4;
static signed char sc = 100;
static char buf[8] = "abcdefg";
static char *p = buf;
static struct two tw = { 1, 2 };
static unsigned char lock;
int main(void) {
  unsigned a = __atomic_load_n(&u, __ATOMIC_ACQUIRE);
  __atomic_store_n(&u, a * 5, __ATOMIC_RELEASE);
  unsigned b = __atomic_exchange_n(&u, 9, __ATOMIC_SEQ_CST);
  unsigned exp = 9;
  _Bool c1 = __atomic_compare_exchange_n(&u, &exp, 12, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED);
  _Bool c2 = __atomic_compare_exchange_n(&u, &exp, 13, 1, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
  printf("%u %u %d %d %u %u\n", a, b, c1, c2, exp, u);
  long f1 = __atomic_fetch_add(&l, 10, __ATOMIC_RELAXED);
  long f2 = __atomic_sub_fetch(&l, 1, __ATOMIC_SEQ_CST);
  long f3 = __atomic_fetch_nand(&l, 7, __ATOMIC_SEQ_CST);
  long f4 = __atomic_or_fetch(&l, 0x30, __ATOMIC_SEQ_CST);
  signed char s1 = __atomic_add_fetch(&sc, 100, __ATOMIC_SEQ_CST);
  printf("%ld %ld %ld %ld %ld %d\n", f1, f2, f3, f4, l, s1);
  char *q = __atomic_fetch_add(&p, 2, __ATOMIC_SEQ_CST);
  char *q2 = __atomic_sub_fetch(&p, 1, __ATOMIC_SEQ_CST);
  printf("%c %c %c\n", *q, *q2, *p);
  int s2 = __sync_fetch_and_add(&u, 1);
  int s3 = __sync_add_and_fetch(&u, 1);
  _Bool s4 = __sync_bool_compare_and_swap(&u, 15, 20);
  unsigned s5 = __sync_val_compare_and_swap(&u, 20, 21);
  unsigned s6 = __sync_lock_test_and_set(&u, 30);
  __sync_lock_release(&lock);
  __sync_synchronize();
  printf("%d %d %d %u %u %u\n", s2, s3, s4, s5, s6, u);
  struct two t, n = { 7, 8 }, o;
  __atomic_load(&tw, &t, __ATOMIC_ACQUIRE);
  __atomic_store(&tw, &n, __ATOMIC_RELEASE);
  __atomic_exchange(&tw, &t, &o, __ATOMIC_SEQ_CST);
  struct two e = t, d = { 5, 6 };
  _Bool c3 = __atomic_compare_exchange(&tw, &e, &d, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
  printf("%d %d %d %d %d %d %d\n", t.x, t.y, o.x, o.y, c3, tw.x, tw.y);
  _Bool ts1 = __atomic_test_and_set(&lock, __ATOMIC_ACQUIRE);
  _Bool ts2 = __atomic_test_and_set(&lock, __ATOMIC_ACQUIRE);
  __atomic_clear(&lock, __ATOMIC_RELEASE);
  __atomic_thread_fence(__ATOMIC_ACQ_REL);
  __atomic_signal_fence(__ATOMIC_SEQ_CST);
  printf("%d %d %d %d\n", ts1, ts2, lock, __atomic_always_lock_free(sizeof(long), 0));
  return (int)(u & 0x7f);
}
