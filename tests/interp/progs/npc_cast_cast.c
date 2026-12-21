/* A null pointer constant is an integer constant expression with value 0,
   or one cast to `void *` (C17 6.3.2.3p3): a cast of a null pointer
   constant, even to its own type, is not one (#494). So `c ? &x : e` is an
   `int *` (6.5.15p6) only when `e` is a null pointer constant, and a
   `void *` otherwise: `(void *)(void *)0`, `(V)(V)0` with `typedef void
   *V`, `(void *)(void *)(1-1)` and `(void *)NULL` are not, `(void *)0`,
   `(V)0`, `(void * const)0` and `((void *)0)` are, and `(const void *)0`
   is not (its pointee is qualified), as in GCC 14. */
#include <stddef.h>
#include <stdio.h>
typedef void *V;
typedef void VV;
typedef const void *CV;
int x;
#define T(e)                                                                  \
  printf("%-32s %d %zu\n", #e,                                                \
         _Generic(1 ? &x : e, int *: 1, void *: 0, const void *: 2,           \
                  default: 9),                                                \
         sizeof(*(1 ? &x : e)))
int main(int argc, char **argv) {
  (void)argv;
  int a[4];
  char *q = (char *)a;
  /* The issue's evaluated witness: `void *` arithmetic is by bytes. */
  printf("%td\n", (char *)((argc ? a : (void *)(void *)0) + 1) - q);
  printf("%td\n", (char *)((argc ? a : (void *)(char *)0) + 1) - q);
  printf("%td\n", (char *)((argc ? a : (V)(V)0) + 1) - q);
  printf("%td\n", (char *)((argc ? a : (void *)(void *)(1 - 1)) + 1) - q);
  printf("%td\n", (char *)((argc ? a : (void *)0) + 1) - q);
  printf("%td\n", (char *)((!argc ? (void *)(void *)0 : a) + 1) - q);
  T(0);
  T((void *)0);
  T(((void *)0));
  T((void *)(void *)0);
  T((void *)((void *)0));
  T(((void *)(void *)0));
  T((void *)NULL);
  T((V)0);
  T((V)(V)0);
  T((void *)(V)0);
  T((VV *)0);
  T((void *)(1 - 1));
  T((void *)(void *)(1 - 1));
  T((void *)(char *)0);
  T((const void *)0);
  T((CV)0);
  T((void *const)0);
  T((void *const)(void *const)0);
  T((void *volatile)0);
  T((void *)(const void *)0);
  T((void *)(long)0);
  T((void *)(long)(void *)0);
  T((void *)(_Bool)0);
  T((void *)'\0');
  T((void *)(1 ? 0 : 0));
  T((void *)(int)0.0);
  /* The other operand first. */
  printf("%d %zu\n", _Generic(1 ? (void *)(void *)0 : &x, int *: 1, void *: 0),
         sizeof(*(1 ? (void *)(void *)0 : &x)));
  /* Equality: a cast null pointer constant still compares as a null
     pointer, converted to the other operand's type (6.5.9p5). */
  int *p = &x, *n = 0;
  printf("%d %d %d %d\n", p == (void *)(void *)0, n == (void *)(void *)0,
         (V)(V)0 != p, (void *)(void *)(1 - 1) == n);
  /* Conversions as if by assignment: `void *` converts to `int *`. */
  int *r = (void *)(void *)0;
  p = (V)(V)0;
  printf("%d %d\n", r == 0, p == 0);
  /* An object pointer compared with a `void *` converts to `void *`
     (6.5.9p5): `(void *)(void *)0` does not convert to the pointer to a
     variable length array, whose bound is set only in the arm not taken. */
  int k = 1;
  printf("%d %d %d\n", (0 ? (int (*)[++k])0 : 0) != (void *)(void *)0,
         (void *)(void *)0 == (0 ? (int (*)[++k])0 : 0), k);
  /* The atomic lock-free queries take a null pointer value, constant
     cast or not, as having the type's usual alignment, as GCC 14 does. */
  printf("%d %d %d %d %d %d\n", (int)__atomic_always_lock_free(4, (void *)0),
         (int)__atomic_always_lock_free(4, (void *)(void *)0),
         (int)__atomic_always_lock_free(4, (V)(V)0),
         (int)__atomic_always_lock_free(4, (void *)(void *)(1 - 1)),
         (int)__atomic_always_lock_free(4, (char *)0),
         (int)__atomic_is_lock_free(4, (void *)(void *)0));
  return 0;
}
