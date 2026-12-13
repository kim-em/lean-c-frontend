/* Distinct bit-fields that share a byte are distinct scalar objects, so
   modifying both in one expression is not an unsequenced conflict
   (C11 6.5p2, 3.14). */
#include <stdio.h>
struct S { unsigned a : 3, b : 3; };
int main(void) {
  struct S s = {1, 2};
  int r = s.a++ + s.b++;
  printf("%d %u %u\n", r, s.a, s.b);
  return 0;
}
