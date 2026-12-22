/* Distinct members of a structure, distinct elements of an array and
   1-byte variables are distinct scalar objects, so these unsequenced
   accesses are defined (C17 6.5p2). */
#include <stdio.h>
struct s { int a, b; char c, d; };
int main(void) {
  struct s x = {1, 2, 3, 4};
  int r1 = (x.a = 5) + x.b + (x.c = 6) + x.d;
  int a[3] = {1, 2, 3};
  int r2 = (a[0] = 7) + a[1] + (a[2] = 8);
  char c = 5;
  unsigned char d = 6;
  int r3 = (c = 9) + d;
  printf("%d %d %d %d %d %d\n", r1, r2, r3, x.a, a[0], c);
  return 0;
}
