/* A checking builtin whose destination is too small aborts, as glibc's
   __chk_fail does (#100). */
#include <stdio.h>
int main(void) {
  char buf[4];
  printf("before\n");
  fflush(stdout);
  __builtin___strcpy_chk(buf, "abcd", sizeof buf);
  printf("not reached\n");
  return 0;
}
