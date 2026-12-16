/* __strcat_chk scans the destination only up to its size: one without a
   terminator there is a check failure, as in glibc, not a read past it
   (#121). */
#include <stdio.h>
int main(void) {
  char d[2] = {'a', 'b'};
  printf("before\n");
  fflush(stdout);
  __builtin___strcat_chk(d, "c", sizeof d);
  printf("not reached\n");
  return 0;
}
