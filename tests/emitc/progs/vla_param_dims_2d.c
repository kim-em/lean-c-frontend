/* emitc-ubsan */
/* A split parameter of type int (*)[n][n] (#219 review): the body
   recomputes both bounds from the incoming parameter's type through null
   pointers, the inner one as sizeof (*(*(0 ? p_in : 0))) / sizeof
   (*(*(*(0 ? p_in : 0)))). Written with subscripts, sizeof (*(0 ? p_in :
   0))[0], the operand is a variable length array, which sizeof evaluates:
   arithmetic on a null pointer, which Clang's sanitizer reports
   (tests/emitc/ubsan.sh). */
#include <stdio.h>
int f(int n, int (*p)[n][n]) {
  (*p)[0][0] = 7;
  return (*p)[0][0] + (int)(sizeof *p / sizeof (*p)[0]);
}
int g(int n, int m, int (*p)[n][m][2]) {
  (*p)[1][0][1] = 5;
  return (*p)[1][0][1] + (int)(sizeof (*p)[0] / sizeof (*p)[0][0]);
}
int main(void) {
  int a[3][3] = {0};
  int b[2][4][2] = {0};
  printf("%d %d\n", f(3, &a), g(2, 4, &b));
  return 0;
}
