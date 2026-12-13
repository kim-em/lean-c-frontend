/* K&R definitions, with promoted incoming types. */
#include <stdio.h>
int add(a, b) int a, b; { return a + b; }
double scale(f, c) float f; char c; { return f * c; }
int count(s) const char *s; { int n = 0; while (*s++) n++; return n; }
int noparams() { return 42; }
short narrow(x) short x; { return x * 2; }
int main(void) {
  printf("%d %g %d %d %d\n", add(2, 3), scale(1.5f, 4), count("hello"), noparams(), narrow(100));
  return add(1, 1);
}
