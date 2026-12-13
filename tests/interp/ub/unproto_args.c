/* expect-ub: incompatible-call */
#include <stdio.h>
int add();
int main(void) {
  printf("%d\n", add(1));
  return 0;
}
int add(int a, int b) { return a + b; }
