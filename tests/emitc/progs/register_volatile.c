/* register and volatile locals, volatile through pointers. */
#include <stdio.h>
int main(void) {
  register int r = 3;
  register int acc = 0;
  for (register int i = 0; i < 5; i++) acc += i * r;
  volatile int v = 0;
  volatile int *vp = &v;
  for (int i = 0; i < 10; i++) *vp += i;
  volatile struct { int a; unsigned b : 4; } vs = { 1, 2 };
  vs.b += 9;
  vs.a = vs.b;
  printf("%d %d %d %d\n", acc, v, vs.a, vs.b);
  return acc;
}
