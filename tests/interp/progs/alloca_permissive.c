/* lean-cfront-flags: -fpermissive gcc-flags: -fpermissive */
/* With -fpermissive, an undeclared alloca in a GNU dialect is implicitly
   declared with the builtin's type, void *(size_t), as in GCC: every call
   is the builtin, the first and the later ones (#365). */
#include <stdio.h>

static int f(int n) {
  char *p = alloca(n);
  char *q = alloca(n + 1);
  p[0] = 1; q[n] = 2;
  return p[0] + q[n] + (p != q);
}

int main(void) {
  int t = 0;
  for (int i = 1; i <= 3; i++) t += f(i);
  char *r = alloca(2);
  r[1] = 7;
  printf("%d %d\n", t, r[1]);
  return 0;
}
