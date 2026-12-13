/* The expressions of an initialiser list are indeterminately sequenced
   (C11 6.7.9p23): with side effects and no call, both orders are allowed. */
#include <stdio.h>
int main(void) {
  int i = 0;
  int a[] = {i++, i++};
  printf("%d %d %d\n", a[0], a[1], i);
  return 0;
}
