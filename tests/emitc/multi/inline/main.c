#include <stdio.h>
int sq(int);
int cube(int);
int use_a(int), use_b(int);
int main(void) {
  printf("%d %d %d %d\n", sq(3), cube(2), use_a(4), use_b(5));
  return 0;
}
