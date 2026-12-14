#include <stdio.h>
int one(int), two(int);
const char *one_tag(void), *two_tag(void);
static int state = -5;
static int helper(int x) { return x * state; }
int main(void) {
  int a = one(1), b = two(2), c = one(3), d = two(4);
  printf("%d %d %d %d %s %s %d\n", a, b, c, d, one_tag(), two_tag(), helper(2));
  return 0;
}
