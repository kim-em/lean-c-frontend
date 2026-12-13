/* Anonymous structures and unions (C11 6.7.2.1p13). */
#include <stdio.h>
struct v { int kind; union { struct { int x, y; }; long both; }; int tail; };
static struct v gv = { 1, .x = 2, .y = 3, .tail = 4 };
static struct v gw = { .both = 77 };
int main(void) {
  struct v a = { 5, { { 6, 7 } }, 8 };
  a.y += 10;
  printf("%d %d %d %d\n", a.kind, a.x, a.y, a.tail);
  printf("%d %d %d %d %ld\n", gv.kind, gv.x, gv.y, gv.tail, gw.both);
  struct v b = { .y = 9 };
  printf("%d %d %d\n", b.x, b.y, b.tail);
  return a.y;
}
