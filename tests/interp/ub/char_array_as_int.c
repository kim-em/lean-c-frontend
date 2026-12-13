/* expect-ub: effective-type */
#include <stdio.h>
int main(void) {
  _Alignas(int) char buf[8] = {1, 0, 0, 0, 2, 0, 0, 0};
  int *p = (int *)buf;
  printf("%d\n", p[1]);
  return 0;
}
