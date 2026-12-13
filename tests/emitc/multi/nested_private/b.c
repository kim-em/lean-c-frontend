#include <stdio.h>
struct Inner { int a, b; };
struct Outer { struct Inner i; };
int fa(void);
int main(void) {
  struct Outer o = { { 1, 2 } };
  printf("%d %d %zu\n", fa(), o.i.b, sizeof o);
  return 0;
}
