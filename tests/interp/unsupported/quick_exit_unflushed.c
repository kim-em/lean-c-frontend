/* expect-unsupported: exit-unflushed */
/* Output written after the last fflush(stdout) is unflushed; fflush(stderr)
   does not flush stdout. */
#include <stdio.h>
#include <stdlib.h>
int main(void) {
  printf("kept\n");
  fflush(stdout);
  putchar('x');
  fflush(stderr);
  quick_exit(0);
}
