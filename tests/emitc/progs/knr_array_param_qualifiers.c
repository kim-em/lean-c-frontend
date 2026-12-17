/* K&R parameters declared as arrays with qualifiers or `static` in the
   brackets (C11 6.7.6.3p7, 6.9.1p6; #165): the output declares a
   qualified one in its parameter list with the qualifiers, so that its
   outer bound stays on it. */
#include <stdio.h>
int f(a) int a[static 3]; { return a[2]; }
int g(a, n) int n; int a[const static n]; { return a[0] + n; }
int h(a, n) int n; int a[restrict volatile n]; { a++; return a[0]; }
int k(x, a) float x; int a[const (int)x]; { return a[0] + (int)sizeof (a); }
int m(a, b) int a[const static 2]; int b[a[0]]; { return b[1]; }
int main(void) {
  int v[3] = { 2, 5, 7 };
  printf("%d %d %d\n", f(v), g(v, 3), h(v, 2));
  printf("%d %d\n", k(2.5f, v), m(v, v));
  return 0;
}
