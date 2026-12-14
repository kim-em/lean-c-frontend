#include <stdio.h>
#include "shared.h"
int scaled(int);
int thrice(int);
static inline int twice(int x) { return x + x + 1; }
int main(void) {
  printf("%d %d %d %s %s %s\n", clamp(12, 0, 10), clamp(-3, 0, 10), scaled(9),
         sign_name(-2), sign_name(0), sign_name(7));
  printf("%d %d %d\n", clamp_address() == clamp, clamp_address()(40, 1, 20), twice(thrice(2)));
  return 0;
}
