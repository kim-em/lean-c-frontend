/* printf("%.Ns") of an unterminated array of at least N bytes is defined. */
#include <stdio.h>
int main(void) {
  char a[2] = {'A', 'B'};
  printf("[%.2s] [%.1s] [%.0s]\n", a, a, a);
  return 0;
}
