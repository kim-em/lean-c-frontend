/* The atomic builtins' names are hidden by declarations too (#477): a
   static function and a block-scope pointer, as in GCC 14. */
#include <stdio.h>
static int x = 2;
static int load_before(void) { return __atomic_load_n(&x, __ATOMIC_SEQ_CST); }
static int __atomic_load_n(int *p, int m) { (void)m; return *p + 40; }
static int add(int *p, int v) { return *p * 100 + v; }
int main(void) {
  printf("%d %d\n", load_before(), __atomic_load_n(&x, 0));
  {
    int (*__sync_fetch_and_add)(int *, int) = add;
    printf("%d\n", __sync_fetch_and_add(&x, 1));
  }
  int old = __sync_fetch_and_add(&x, 1);
  printf("%d %d\n", old, x);
  return 0;
}
