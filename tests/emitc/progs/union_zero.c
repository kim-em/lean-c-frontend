/* A union initialiser that selects a member other than the first with a
   zero value keeps the member. */
#include <stdio.h>
union U { int *p; int a[2]; };
union V { char c; struct { int x, y; }; };
union U u = { .a = {} };
union U u0 = { .p = 0 };
union V v = { .x = 0 };
struct S { int k; union U u; } s = { 1, { .a = { 0, 0 } } };
int main(void) {
  printf("%d %d %d %d\n", u.a[1], v.y, s.k, s.u.a[0]);
  return 0;
}
