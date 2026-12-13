/* expect-ub: signed-overflow */
/* The signed overflow in a part of a complex constant expression in a
   function body happens at run time: the expression is not folded. */
#include <stdio.h>
int main(void) {
  double _Complex z = __builtin_complex((double)(2147483647 + 1), 0.0);
  printf("%g\n", __real__ z);
  return 0;
}
