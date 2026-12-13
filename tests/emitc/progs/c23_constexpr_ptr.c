/* lean-cfront: -std=gnu23 --no-check */
/* Named constants inside the arithmetic of static pointer initialisers
   (--no-check: the checker does not yet accept these initialisers). */
#include <stdio.h>
constexpr int k = 1;
constexpr int j = 2;
int a[5] = { 10, 11, 12, 13, 14 };
int *p = a + (k + 1);
int *q = a + (-j + 4);
int *r = a + (k ? 3 : 1);
int main(void) {
  printf("%d %d %d\n", *p, *q, *r);
  return 0;
}
