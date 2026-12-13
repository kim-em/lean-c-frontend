/* expect-ub: indeterminate-read */
#include <stdio.h>
int main(void) {
  goto skip;
  {
    int v = 5;
  skip:
    printf("%d\n", v);
  }
  return 0;
}
