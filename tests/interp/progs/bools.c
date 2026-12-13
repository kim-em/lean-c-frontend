/* _Bool semantics. */
#include <stdio.h>
#include <stdbool.h>
int main(void) {
  _Bool b = 5; bool c = 0.25; bool d = (void *)0;
  printf("%d %d %d %zu\n", b, c, d, sizeof b);
  b++; printf("%d\n", b);
  b--; printf("%d\n", b);
  b--; printf("%d\n", b);
  b = !b; b += 7; printf("%d\n", b);
  int x = 3; bool e = &x; printf("%d %d\n", e, (bool)(x - 3));
  bool arr[3] = { 2, 0, -1 }; printf("%d%d%d\n", arr[0], arr[1], arr[2]);
  return true + true;
}
