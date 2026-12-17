/* expect-ub: unsequenced */
/* The size expression of a type name is a subexpression of the enclosing
   expression (C17 6.5p2, #161): the increment of i and the read of i in
   the other operand of + are unsequenced. */
#include <stdio.h>
int main(void) {
  int i = 3;
  unsigned long s = sizeof (int[i++]) + i;
  printf("%lu\n", s);
  return 0;
}
