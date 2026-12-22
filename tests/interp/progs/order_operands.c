/* Unspecified order of operand evaluation, with calls sharing state. The
   operands of `-` may be evaluated in either order; the values of an
   initialiser list are evaluated each at its own step, in step order
   (decision 56). */
#include <stdio.h>
static int state = 1;
static int dbl(void) { state *= 2; return state; }
static int inc(void) { state += 3; return state; }
int main(void) {
  int r = dbl() - inc();
  printf("%d %d\n", r, state);
  int arr[2] = { dbl(), inc() };
  printf("%d %d %d\n", arr[0], arr[1], state);
  return 0;
}
