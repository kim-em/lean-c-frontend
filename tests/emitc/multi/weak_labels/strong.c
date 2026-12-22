#include <stdio.h>
int dispatch(int op) { return 100 + op; }
int api(int);
int main(void) {
  int a = api(0), b = api(1), c = api(2), d = dispatch(1);
  printf("%d %d %d %d\n", a, b, c, d);
  return a + b + c + d == 15 + 7 + 10 + 101 ? 0 : 1;
}
