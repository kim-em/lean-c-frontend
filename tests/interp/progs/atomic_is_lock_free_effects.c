/* A folded `__atomic_is_lock_free` evaluates its pointer argument where
   GCC does (#147; docs/AST.md, *Builtins*): a comma expression, through
   casts, pointer additions and conditional expressions; not `p++`, a
   call or `&a[i++]`. GCC's `atomic_is_lock_free` is the builtin. The
   library is asked for an object that is not lock-free, the argument
   evaluated. */
#include <stdatomic.h>
#include <stdio.h>
int side, calls, i, one = 1, zero = 0;
_Atomic int x;
int a[8], *p = a;
struct big { char c[24]; } b;
int *f(void) { calls++; return a; }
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
  r = __atomic_is_lock_free(4, p++) + atomic_is_lock_free(p++);
  printf("%d %d\n", r, (int)(p - a));
  r = __atomic_is_lock_free(4, f()) + __atomic_is_lock_free(4, &a[i++]);
  printf("%d %d %d\n", r, calls, i);
  r = __atomic_is_lock_free(4, (++side, p++));
  printf("%d %d %d\n", r, side, (int)(p - a));
  r = __atomic_is_lock_free(4, one ? (side++, p) : p) + __atomic_is_lock_free(4, zero ? (side++, p) : p);
  printf("%d %d\n", r, side);
  r = __atomic_is_lock_free(4, side++ ? p++ : p);
  printf("%d %d %d\n", r, side, (int)(p - a));
  r = __atomic_is_lock_free(4, (side++, p) + 1) + __atomic_is_lock_free(4, p + side++);
  printf("%d %d\n", r, side);
  r = __atomic_is_lock_free(4, (int *)(char *)(side++, p));
  printf("%d %d\n", r, side);
  r = __atomic_is_lock_free(4, p + (side++, 1)) + __atomic_is_lock_free(4, &a[(side++, 1)]);
  printf("%d %d\n", r, side);
  r = __atomic_is_lock_free(4, side++ ? p : a) + __atomic_is_lock_free(4, side++ ? p + 1 : p);
  printf("%d %d\n", r, side);
  r = __atomic_is_lock_free(4, side++ ? (int *)0 : p);
  r += __atomic_is_lock_free(4, &*(side++, p));
  printf("%d %d\n", r, side);
  return 0;
}
