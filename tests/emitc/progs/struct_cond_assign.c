/* Structure values through ?:, chained assignment, member access on rvalues. */
#include <stdio.h>
struct s { int a; int arr[3]; };
struct s make(int v) { struct s r = { v, { v, v + 1, v + 2 } }; return r; }
int main(void) {
  struct s x = make(1), y = make(10), z;
  int c = 1;
  z = c ? x : y;
  printf("%d %d\n", z.a, (c ? y : x).arr[2]);
  int a, b, d;
  a = b = d = 7;
  double f;
  int i = f = 3.75;
  printf("%d %d %d %g %d\n", a, b, d, f, i);
  printf("%d %d\n", make(5).arr[1], make(6).a);
  struct s w;
  w = z = y;
  return w.arr[0] + z.a;
}
