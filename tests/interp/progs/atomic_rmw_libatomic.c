/* Read-modify-writes of objects that are not lock-free (an `_Atomic
   unsigned __int128`, and an int and a pointer in a packed structure):
   compound assignment, `++` and `--`, and the fetch builtins, as
   compare-exchange loops through the generic libatomic functions
   (docs/AST.md, Atomic operations). GCC calls `__atomic_fetch_add_16` and
   friends, or loops through `__atomic_compare_exchange_16`. */
#include <stdio.h>
#include <stdatomic.h>
_Atomic unsigned __int128 x = 5;
_Atomic __int128 sx = -3;
unsigned __int128 v = 7;
struct __attribute__((packed)) P { char c; int i; int *p; } s = { 'c', 40, 0 };
int arr[10];
static void pr(const char *n, unsigned __int128 a) {
  printf("%s %llx:%016llx\n", n, (unsigned long long)(a >> 64), (unsigned long long)a);
}
int main(void) {
  pr("post", x++);
  pr("pre", ++x);
  pr("add", x += v);
  pr("mul", x *= ((unsigned __int128)1 << 64) + 3);
  pr("shl", x <<= 3);
  pr("div", x /= 5);
  pr("dec", x--);
  pr("sx", sx -= 10);
  pr("fadd", __atomic_fetch_add(&x, 1, __ATOMIC_RELAXED));
  pr("addf", __atomic_add_fetch(&x, 1, __ATOMIC_ACQ_REL));
  pr("nand", __atomic_nand_fetch(&x, 0xff, __ATOMIC_SEQ_CST));
  pr("xor", __atomic_fetch_xor(&x, v, __ATOMIC_RELEASE));
  /* GCC 13 and 15 call __sync_fetch_and_or_16 and so on for the __sync
     builtins on 16-byte objects, which libatomic does not define: they are
     tested on a packed member instead. */
  pr("now", x);
  x = 42;
  pr("xchg", atomic_exchange(&x, 9));
  x = 0;
  pr("rel", x);
  pr("c11", atomic_fetch_sub(&x, 2));
  pr("final", x);
  printf("sync %d", __sync_fetch_and_or(&s.i, 0x100));
  printf(" %d", __sync_and_and_fetch(&s.i, ~0xf));
  printf(" %d", __sync_val_compare_and_swap(&s.i, 0, 1));
  printf(" %d", __sync_bool_compare_and_swap(&s.i, s.i, 41));
  printf(" %d", __sync_lock_test_and_set(&s.i, 39));
  __sync_lock_release(&s.i);
  printf(" %d\n", s.i);
  s.i = 40;
  int a = __atomic_fetch_add(&s.i, 2, __ATOMIC_SEQ_CST);
  int b = __atomic_sub_fetch(&s.i, 1, __ATOMIC_SEQ_CST);
  s.p = arr;
  int *q = __atomic_fetch_add(&s.p, sizeof(int), __ATOMIC_SEQ_CST);
  __sync_add_and_fetch(&s.p, 3 * sizeof(int));
  int *r = __atomic_fetch_add(&s.p, 2 * sizeof(int), __ATOMIC_SEQ_CST);
  printf("%d %d %d %d %d %d\n", a, b, s.i, (int)(q - arr), (int)(r - arr), (int)(s.p - arr));
  struct P *ps = &s;
  int k = 0;
  __atomic_fetch_or(&ps[k++].i, 3, __ATOMIC_SEQ_CST);
  printf("%d %d\n", s.i, k);
  return 0;
}
