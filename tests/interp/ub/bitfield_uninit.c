/* expect-ub: indeterminate-read */
#include <stdio.h>
struct S { unsigned a : 3, b : 5; };
int main(void) {
  struct S s;
  printf("%u\n", s.b);
  return 0;
}
