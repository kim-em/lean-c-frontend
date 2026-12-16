/* The third operand of an overflow predicate gives only its type: it is
   not evaluated when it has no side effect (an indeterminate or null
   witness is not read), and only its side effects are when it has some
   (#121). */
#include <stdio.h>
#include <limits.h>
int main(int argc, char **argv) {
  (void)argv;
  int witness;
  int *np = 0;
  int x = 0;
  printf("%d\n", __builtin_add_overflow_p(argc, 0, witness));
  printf("%d\n", __builtin_add_overflow_p(argc, 0, *np));
  int q = __builtin_add_overflow_p(argc, INT_MAX, (x++, witness));
  printf("%d %d\n", q, x);
  int *p = &x;
  q = __builtin_add_overflow_p(argc, 0, *p++);
  printf("%d %td\n", q, p - &x);
  return 0;
}
