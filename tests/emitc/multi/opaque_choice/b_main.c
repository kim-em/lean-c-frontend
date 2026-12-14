#include <stdio.h>
struct H;
struct H *make(void);
int val(struct H *);
void bump(struct H *, int);
int other(void);
int main(void) {
  struct H *h = make();
  bump(h, 4);
  printf("%d %d\n", val(h), other());
  return val(h);
}
