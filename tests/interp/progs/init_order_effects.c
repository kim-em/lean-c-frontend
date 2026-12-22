/* The expressions of an initialiser list are indeterminately sequenced
   (C11 6.7.9p23): each is evaluated at its own step, in step order
   (decision 56), so with side effects and no call the interpreter gives
   the one result of that order, `0 1`, as GCC -O0 does. */
#include <stdio.h>
int main(void) {
  int i = 0;
  int a[] = {i++, i++};
  printf("%d %d %d\n", a[0], a[1], i);
  return 0;
}
