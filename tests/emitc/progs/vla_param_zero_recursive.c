/* emitc-cflags: -fsanitize=bounds -fsanitize-trap=bounds */
/* A parameter whose bound, over elements of size 0, a typeof operand
   sets, and a later parameter's bound that calls the function again
   (#207, Codex review): the output does not split the parameter, and the
   body refers to the bound through the parameter's type, so each call has
   its own. When the declarator stored the bound to a thread-local object
   for the body to read back, the inner call overwrote it (5 became 1), and
   the access to element 4 trapped under the bounds sanitizer. */
#include <stdio.h>
struct E {};
int f(int, void *, struct E (*)[*], int (*)[*]);
int f(int n, void *p, __typeof__(*(struct E (*)[n])p) *q, int (*r)[n > 1 ? f(1, p, p, 0) : 1]) {
  (*q)[n - 1] = (struct E){};
  return (int)sizeof *q + (q != 0);
}
int main(void) {
  int x[4];
  printf("%d\n", f(5, x, (void *)x, 0));
  return 0;
}
