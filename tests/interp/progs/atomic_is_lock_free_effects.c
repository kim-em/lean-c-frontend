/* `__atomic_is_lock_free` evaluates its pointer argument (C11 7.1.4p1, for
   `atomic_is_lock_free`), as GCC does here (#147): with side effects it is
   `((void)p, 1)`; the library is asked for an object that is not
   lock-free. */
#include <stdatomic.h>
#include <stdio.h>
int side;
_Atomic int x;
struct big { char c[24]; } b;
int main(void) {
  int r = __atomic_is_lock_free(4, (++side, &x));
  printf("%d %d\n", r, side);
  r = atomic_is_lock_free((++side, &x));
  printf("%d %d\n", r, side);
  r = __atomic_is_lock_free(24, (++side, &b));
  printf("%d %d\n", r, side);
  r = __atomic_is_lock_free(4, (++side, (void *)0));
  printf("%d %d\n", r, side);
  r = __atomic_always_lock_free(4, &x) + __atomic_is_lock_free(4, &x);
  printf("%d %d\n", r, side);
  return 0;
}
