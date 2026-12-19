/* Initialiser values that name the object they initialise (issues #166,
   #233 and #178): each value is evaluated at its own step, after the
   stores of the steps before it (decision 56), as GCC does at -O0 when
   the steps are in layout order, and as the --emit=c output does, whose
   assignments follow the steps. A value reads an earlier step's store
   (`{ 1, a[0] }`, the members of a nested aggregate, a `for` clause's
   object), and a value that writes a later subobject comes after the
   zero step before it (`b[1]` ends as 9). The same in list order against
   layout order is tests/interp/listorder/init_self_reference.c. */
#include <stdio.h>
struct P { int x, y; };
struct Q { struct P p; int a[2]; int z; };
int main(void) {
  int a[2] = { 1, a[0] };
  int b[3] = { [0] = 1, [2] = (b[1] = 9, 2) };
  struct P p = { 3, (p.x = 8, p.x + 1) };
  struct Q q = { { 1, q.p.x + 1 }, { q.p.y * 10, q.a[0] + 1 }, q.a[1] + q.p.x };
  int r = 0;
  for (int c[2] = { 5, c[0] + 1 }; r == 0; r = c[1]) ;
  printf("%d %d %d %d %d %d %d %d %d %d %d\n", a[0], a[1], b[0], b[1], b[2], p.x, p.y,
         q.p.y, q.a[0], q.a[1], q.z);
  return a[1] + b[1] + r;
}
