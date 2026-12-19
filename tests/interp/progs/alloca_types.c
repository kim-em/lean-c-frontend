/* The declarations of alloca GCC takes as its builtin's (#365): one integer
   parameter as wide as size_t, of either signedness, and a pointer result,
   the builtin's value converted to it; and the callee through parentheses,
   `*` and `&`. */
#include <stdio.h>
#include <string.h>

char *alloca(long);

static int f(int n) {
  char *a = alloca(n);
  char *b = (&alloca)(n);
  char *c = (*alloca)(n);
  char *d = (**alloca)(n);
  char *e = (&*alloca)(n);
  memset(a, 1, n); memset(b, 2, n); memset(c, 3, n); memset(d, 4, n); memset(e, 5, n);
  return a[n - 1] + b[0] + c[n / 2] + d[0] + e[n - 1] + (a != b) + (b != c) + (d != e);
}

int main(void) {
  int t = 0;
  for (int i = 1; i <= 6; i++) t += f(i);
  printf("%d\n", t);
  return 0;
}
