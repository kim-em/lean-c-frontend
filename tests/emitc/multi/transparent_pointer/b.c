#include <stdio.h>
union U { int *p; long *l; };
int get(union U *u);
int twice(int *p);
int main(void) {
  int k = 21;
  union U u = { &k };
  printf("%d %d\n", get(&u), twice(&k));
  return get(&u) - 21;
}
