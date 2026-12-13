/* expect-ub: out-of-bounds */
/* printf("%.3s") of an unterminated array shorter than the precision. */
#include <stdio.h>
int main(void) {
  char a[2] = {'A', 'B'};
  printf("%.3s\n", a);
  return 0;
}
