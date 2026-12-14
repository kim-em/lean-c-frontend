#include <stdio.h>
extern _Thread_local int tl_counter;
extern __thread long tl_zero;
extern _Thread_local int tl_array[4];
int *private_addr(void);
int bump(void);
int main(void) {
  int a = bump(), b = bump();
  tl_array[2] += tl_counter;
  *private_addr() *= 3;
  int *pa = &tl_counter;
  *pa += 100;
  printf("%d %d %d %ld %d %d %d\n", a, b, tl_counter, tl_zero, tl_array[2], *private_addr(), (int)sizeof tl_array);
  return 0;
}
