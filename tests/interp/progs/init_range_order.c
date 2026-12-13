/* A GNU range initialiser's value is evaluated once, into a temporary that
   the range's other elements read; the initialiser's calls may come in
   either order (C11 6.7.9p23). */
#include <stdio.h>
static int n;
static int f(void) { return ++n; }
static int g(void) { return n * 10; }
int main(void) {
  int a[3] = {[0 ... 1] = f(), [2] = g()};
  printf("%d %d %d %d\n", a[0], a[1], a[2], n);
  return 0;
}
