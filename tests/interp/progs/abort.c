/* abort() terminates abnormally. */
#include <stdio.h>
#include <stdlib.h>
static void check(int ok) { if (!ok) abort(); }
int main(void) {
  check(1);
  printf("before\n");
  check(0);
  printf("not reached\n");
  return 0;
}
