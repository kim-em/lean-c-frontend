/* _Atomic objects and the <stdatomic.h> operations (C11 7.17): the
   operators, the generic functions with explicit orders, flags, fences. */
#include <stdatomic.h>
#include <stdio.h>
struct pair { int a, b; };
static _Atomic int counter = 5;
static _Atomic(long) total;
static int arr[4] = { 10, 20, 30, 40 };
static int *_Atomic cursor = arr;
static _Atomic double level = 1.5;
static _Atomic struct pair pr = { 1, 2 };
static atomic_flag flag = ATOMIC_FLAG_INIT;
int main(void) {
  counter += 3;
  counter++;
  ++counter;
  counter--;
  counter <<= 1;
  counter *= 3;
  total = counter;
  total -= 7;
  int old = counter++;
  level = level * 2.0;
  level = level + 1;
  cursor++;
  cursor += 2;
  cursor--;
  printf("%d %d %ld %g %d\n", counter, old, total, level, *cursor);
  atomic_store_explicit(&counter, 100, memory_order_release);
  int v = atomic_load_explicit(&counter, memory_order_acquire);
  int prev = atomic_exchange_explicit(&counter, 7, memory_order_acq_rel);
  int f = atomic_fetch_add_explicit(&counter, 5, memory_order_relaxed);
  int g = atomic_fetch_sub(&counter, 2);
  int h = atomic_fetch_or(&counter, 0x100);
  int i = atomic_fetch_and(&counter, 0xff);
  int j = atomic_fetch_xor(&counter, 1);
  printf("%d %d %d %d %d %d %d %d\n", v, prev, f, g, h, i, j, atomic_load(&counter));
  int expected = 11;
  _Bool ok1 = atomic_compare_exchange_strong(&counter, &expected, 42);
  expected = 0;
  _Bool ok2 = atomic_compare_exchange_strong_explicit(&counter, &expected, 1,
      memory_order_seq_cst, memory_order_relaxed);
  long e2 = 0;
  while (!atomic_compare_exchange_weak(&total, &e2, e2 + 1)) {}
  printf("%d %d %d %d %ld\n", ok1, ok2, expected, counter, total);
  struct pair p = atomic_load(&pr);
  struct pair q = { p.b, p.a };
  atomic_store(&pr, q);
  struct pair r = atomic_exchange(&pr, p);
  struct pair want = p, got;
  _Bool ok3 = atomic_compare_exchange_strong(&pr, &want, q);
  got = pr;
  printf("%d %d %d %d %d %d %d\n", p.a, p.b, r.a, r.b, ok3, got.a, got.b);
  double d = atomic_load_explicit(&level, memory_order_relaxed);
  atomic_store_explicit(&level, d / 4, memory_order_relaxed);
  double d2 = atomic_exchange(&level, 9.0);
  printf("%g %g %g\n", d, d2, level);
  _Bool t1 = atomic_flag_test_and_set(&flag);
  _Bool t2 = atomic_flag_test_and_set_explicit(&flag, memory_order_acquire);
  atomic_flag_clear(&flag);
  _Bool t3 = atomic_flag_test_and_set(&flag);
  _Atomic struct pair lp = { 3, 4 }, lz = { 0 };
  _Atomic int li = counter + 1;
  struct pair lq = lp, lr = lz;
  printf("%d %d %d %d %d\n", lq.a, lq.b, lr.a, lr.b, li);
  atomic_thread_fence(memory_order_seq_cst);
  atomic_signal_fence(memory_order_acquire);
  printf("%d %d %d %d\n", t1, t2, t3, atomic_is_lock_free(&counter));
  return counter & 0x7f;
}
