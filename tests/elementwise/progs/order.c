/* The operands of a builtin are unsequenced with the other arguments of a
   call: g() of the second argument may run between the builtin's two
   operands, so each of the three orders is a valid result (order.expect). */
#include <stdio.h>
static int n;
static double g(void) { return ++n; }
int main(void) {
  printf("%.0f %.0f\n", __builtin_elementwise_maximum(g(), g()), g());
  return 0;
}
