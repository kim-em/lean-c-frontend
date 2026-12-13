/* Jumps past initialisations, loops with block-scope objects and compound literals. emitc-allow: stmt.jump-past-init */
#include <stdio.h>
int main(void) {
  int total = 0;
  for (int i = 0; i < 3; i++) {
    int x = i * 2;
    struct { int v; } s = { x };
    total += s.v + ((int[]){ 1, 2 })[i % 2];
  }
  int n = 0;
  goto mid;
  {
    int y = 5;
mid:
    y = 10;
    n += y;
  }
  int k = ({ static int cnt; ++cnt; }) + ({ static int cnt; cnt += 2; });
  printf("%d %d %d\n", total, n, k);
  switch (n) {
    int hidden;
  case 10:
    hidden = 3;
    printf("%d\n", hidden);
  }
  return total;
}
