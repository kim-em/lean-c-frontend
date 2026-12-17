/* #177: the atomic_flag operations access the flag through their
   volatile atomic_flag * parameter, also when the argument is a void *
   (here hiding a volatile flag). */
#include <stdatomic.h>
#include <stdio.h>
volatile atomic_flag vflag = ATOMIC_FLAG_INIT;
void *vp = (void *)&vflag;
atomic_flag plain = ATOMIC_FLAG_INIT;
int main(void) {
  atomic_flag_clear(vp);
  int a = atomic_flag_test_and_set(vp);
  int b = atomic_flag_test_and_set_explicit(vp, memory_order_acquire);
  atomic_flag_clear_explicit(vp, memory_order_release);
  int c = atomic_flag_test_and_set(&plain);
  int d = atomic_flag_test_and_set(&plain);
  atomic_flag_clear(&plain);
  int e = atomic_flag_test_and_set(&plain);
  printf("%d %d %d %d %d\n", a, b, c, d, e);
  return a;
}
