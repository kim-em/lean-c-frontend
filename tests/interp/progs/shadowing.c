/* Shadowing, nested scopes, typedefs and qualifiers. */
#include <stdio.h>
typedef unsigned long ulong_t;
typedef struct { ulong_t a; const char *b; } rec_t;
int x = 1;
int main(void) {
  printf("%d ", x);
  int x = 2;
  printf("%d ", x);
  { int x = 3; printf("%d ", x); { x++; int x = 10; printf("%d ", x); } printf("%d ", x); }
  printf("%d\n", x);
  const int c = 5; volatile int v = 6; v += c; printf("%d\n", v);
  rec_t r = { 99, "rec" }; rec_t *rp = &r; printf("%lu %s\n", rp->a, rp->b);
  int *restrict rp2 = &x; *rp2 = 8; printf("%d\n", x);
  return 0;
}
