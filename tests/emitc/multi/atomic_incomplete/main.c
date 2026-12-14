#include <stdio.h>
struct S { long v; };
_Atomic struct S g = { 5 };
_Atomic struct S *pass(_Atomic struct S *p);
_Atomic struct S *previous(void);
int main(void) {
  struct S s = *pass(&g);
  struct S t = { s.v * 2 };
  *previous() = t;
  struct S u = g;
  printf("%ld %ld\n", s.v, u.v);
  return previous() == &g ? 0 : 1;
}
