/* A GNU range initialiser in a block-scope static object's initialiser
   (#439): a constant, which GCC 14 accepts, evaluated once at translation
   time; the arm of a constant conditional that is not taken is never
   evaluated (f is never called). */
#include <stdio.h>
static int calls;
int f(void) { return ++calls; }
struct P { int a, b; };
int g(void) {
  static int a[3] = { [0 ... 2] = 1 ? 7 : f() };
  static struct P ps[2] = { [0 ... 1] = { 0 ? f() : 2, 1 ? 3 : f() } };
  static int b[2][2] = { [0 ... 1] = { [0 ... 1] = 0 ? f() : 9 } };
  a[1]++;
  printf("%d %d %d %d %d %d %d %d\n", a[0], a[1], a[2], ps[0].a, ps[1].b, b[0][0], b[1][1], calls);
  return a[1];
}
int main(void) {
  g();
  return g() + calls;
}
