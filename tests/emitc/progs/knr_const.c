/* K&R definitions whose declared parameter types are const and narrower
   than the promoted incoming types. */
#include <stdio.h>
int f(x) const char x; { return x + 1; }
double g(a, b) const float a; const short b; { return a * b; }
int main(void) {
  printf("%d %g\n", f(65), g(1.5f, 3));
  return f(1);
}
