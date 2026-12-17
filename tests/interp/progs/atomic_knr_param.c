/* An old-style definition's atomic parameter: its promoted type is the
   atomic version of its base's promotion (`_Atomic short` to `_Atomic
   int`, as GCC promotes it), and the caller passes an `int` (#143). */
#include <stdio.h>
int g();
int h();
double k();
int main(void) {
  printf("%d %d %d\n", g(7), h(70000), (int)(k(2.5) * 10));
  return 0;
}
int g(x) _Atomic short x; { return x; }
int h(x) _Atomic short x; { return x; }
double k(x) _Atomic float x; { return x; }
