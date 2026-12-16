/* sizeof *p of a volatile pointer to a variable length array, which reads
   p (#141; --emit=c declares the split parameter's incoming copy without
   volatile), and a typedef of variably modified type that sets no bound
   of its own (#150). */
#include <stdio.h>

static unsigned long vsize(int n, int (*volatile p)[n]) { return sizeof *p; }
static unsigned long vsize2(int n, int (*volatile p)[n][n]) { return sizeof (*p)[0]; }

static int alias(int n) {
  typedef int Row[n];
  typedef Row Alias;
  typedef Row *P;
  Alias a;
  P p = &a;
  for (int i = 0; i < n; i++) a[i] = i;
  return (int)(sizeof(Alias) + sizeof *p) + (*p)[n - 1];
}

int main(void) {
  int m[3][3];
  printf("%lu %lu %d\n", vsize(3, &m[0]), vsize2(3, &m), alias(5));
  return 0;
}
