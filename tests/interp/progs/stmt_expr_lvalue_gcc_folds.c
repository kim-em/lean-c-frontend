/* Statement expressions that GCC 14 makes lvalues after folding, and
   their inert items (#392, the review's cases; black-box tests, x86-64 and
   AArch64, -O0 and -O2): a cast to the operand's own type, a `+`, a comma
   expression whose left operand has no side effects and a conditional
   whose condition is an integer constant fold to the lvalue; null
   statements, pragmas and static assertions around the last expression
   statement do not count (`({ x;; })` is `x`). A complex object may be
   qualified. `__alignof__` of one is its type's alignment, not the
   object's. A variably modified type in an unevaluated operand does not
   stop it being an lvalue. */
#include <stdio.h>
struct S { int a; };
struct __attribute__((packed)) P { char c; int i; } pk;
int main(void) {
  int x = 1, y = 2, z = 3, n = 3;
  char c = 'a';
  int *p = &x;
  struct S s = {1};
  ({ (int)x; }) = 10;
  ({ (const int)y; }) += 1;
  ({ +z; })++;
  ({ (char)c; }) = 'b';
  ({ (int *)p; }) = &y;
  ({ (0, x); }) += 5;
  ({ ((void)0, s); }).a = 4;
  ({ 1 ? x : 2; }) *= 2;
  ({ 0 ? x : z; }) = 30;
  printf("%d %d %d %c %d %d\n", x, y, z, c, *p, s.a);
  ({ x;; }) = 7;
  ({ ; _Static_assert(1, ""); x; ; _Static_assert(1, ""); }) += 1;
  int v = ({ x; ; }) + ({ y; _Static_assert(1, ""); });
  printf("%d %d\n", x, v);
  volatile _Complex double vz = 1.0;
  ({ vz; }) = 2.0;
  volatile _Complex double *pz = &({ vz; });
  ({ __real__ vz; }) = 3.0;
  printf("%g %g\n", __real__ *pz, __imag__ vz);
  _Alignas(64) int al = 0;
  printf("%zu %zu %zu %zu %zu %zu\n", __alignof__(({ al; })), __alignof__(al), __alignof__(({ pk.i; })), __alignof__(pk.i),
         __alignof__(*&({ al; })), __alignof__(*&al));
  int a[8] = {0};
  void *vp = a;
  ({ a[sizeof((int (*)[n++])vp) - sizeof(vp)]; }) = 2;
  printf("%d %d\n", a[0], n);
  return 0;
}
