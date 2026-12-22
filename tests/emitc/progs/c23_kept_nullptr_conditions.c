/* lean-cfront: -std=gnu23 */
/* Kept conditions of static conditionals (#367) through a `nullptr_t`
   value converted to a pointer: the conditional in it keeps only its
   evaluated operands (`(int *)(1 ? nullptr : n)`), and a `nullptr_t`
   object read (`(int *)n`, which GCC accepts) is its value, nullptr. */
#include <stdio.h>
int x;
int *fn(typeof(nullptr) n) {
  static int *p = (int *)(1 ? nullptr : n) ? 0 : &x;
  static int *q = (int *)n ? 0 : &x;
  static int *r = (int *)n;
  static int *s = (int *)(0 ? n : nullptr) ? &x : 0;
  return p == &x && q == &x && r == 0 && s == 0 ? &x : 0;
}
int *gp = nullptr ? &x : 0;
int *gq = (int *)nullptr ? 0 : &x;
int main(void) {
  printf("%d %d %d\n", fn(nullptr) == &x, gp == 0, gq == &x);
  return 0;
}
