/* A GNU statement expression whose value is its last expression
   statement, an lvalue (#392). As in GCC 14 (black-box tests, x86-64 and
   AArch64, -O0 and -O2): when the body is only that statement (null
   statements aside) and the lvalue is not of array or function type, not
   qualified or atomic and has no compound literal, the statement
   expression is that lvalue (`({ x; }) = 3`, `&({ x; })`); otherwise its
   value is the lvalue's: an array or function decays, qualifiers are
   dropped, a volatile object is read once, an atomic one loaded, and a
   bit-field's value promotes as the field's does. */
#include <stdio.h>
struct S { int a; char b; double d; };
union U { int i; float f; };
struct B { unsigned u3 : 3; int s5 : 5; unsigned long long w40 : 40; unsigned u32 : 32; _Bool bb : 1; };
struct P { int a, b; };
struct L { int a, b; int arr[3]; };
static int twice(int x) { return x * 2; }
int g[3] = {1, 2, 3};
volatile int vx = 5;
const int cx = 11;
_Atomic int ax = 13;
_Atomic struct P ap = {1, 2};
#define G(e) _Generic((e), int: "int", unsigned: "unsigned", _Bool: "bool", default: "other")
int main(void) {
  /* Plain objects and *p: rvalue uses. */
  int x = 3, *p = &x;
  int y = ({ x; });
  long z = ({ ; x; }) + 1;
  int w = ({ *p; }) + ({ int q = 1; *p + q; });
  printf("%d %ld %d\n", y, z, w);
  /* Arrays and functions decay. */
  int a[4] = {4, 5, 6, 7};
  int *pa = ({ a; }), *pg = ({ ; g; });
  int (*fp)(int) = ({ twice; });
  printf("%d %d %zu %d %d %zu\n", pa[1], pg[2], sizeof ({ a; }), fp(4), ({ twice; })(5), sizeof ({ twice; }));
  /* Structures and unions. */
  struct S s = {1, 'x', 2.5};
  union U u = {.i = 9};
  struct S t = ({ s; });
  union U v = ({ u; });
  printf("%d %c %g %d %d %g\n", t.a, t.b, t.d, v.i, ({ s; }).a, ({ int q = 0; (void)q; s; }).d);
  /* Bit-fields: GCC's type of the field and its promotion. */
  struct B b = {7, -3, 0xFFFFFFFFFFull, 0xFFFFFFFFu, 1};
  printf("%d %d %d %d\n", ({ b.u3; }) - 8 < 0, ({ int q = 0; b.u3 + q; }) - 8 < 0, ({ b.s5; }), ({ ; b.s5; }) * 1);
  printf("%llu %zu %zu %zu %d %d\n", (unsigned long long)(({ b.w40; }) + 1), sizeof (({ b.w40; })),
         sizeof (({ b.u3; })), sizeof ({ b.u32; }), ({ b.u32; }) + 1 == 0, ({ b.bb; }) + 0);
  printf("%s %s %s %s\n", G(({ b.u3; })), G(({ b.u32; })), G(({ b.bb; })), G(({ int q = 0; (void)q; b.s5; })));
  __typeof__(({ b.w40; })) tw = b.w40; tw++;
  __auto_type aw = ({ b.w40; }); aw++;
  printf("%llu %llu %zu %zu\n", (unsigned long long)tw, (unsigned long long)aw, sizeof aw, __alignof__(({ b.u3; })));
  /* Qualified and atomic objects: their values, unqualified. */
  volatile int lv = 6;
  const int lc = 12;
  _Atomic long al = 14;
  __typeof__(({ lc; })) m = 1; m = 2;
  __typeof__(({ lv; })) *mp = &m;
  struct P pp = ({ ap; });
  printf("%d %d %d %d %d %d\n", ({ vx; }), ({ lv; }) + ({ ; lv; }), ({ cx; }), ({ lc; }), m, *mp);
  printf("%d %ld %d %d\n", ({ ax; }), ({ al; }) + 1, pp.a, pp.b);
  /* Compound literals and string literals. */
  struct P cp = ({ (struct P){3, 4}; });
  printf("%d %d %d %s %zu %c\n", ({ (int){42}; }), cp.a, cp.b, ({ "hello"; }), sizeof ({ "hello"; }), ({ "abc"; })[1]);
  /* A register variable, and nested statement expressions. */
  register int r = 21;
  printf("%d %d %d %d\n", ({ r; }), ({ r; }) + 1, ({ ({ x; }); }), ({ int k = ({ x; }); ({ k; }); }));
  /* A structure whose lifetime ends with the block is copied out. */
  struct L l = ({ struct L s1 = {1, 2, {3, 4, 5}}; s1; });
  printf("%d %d %d %d\n", l.a, l.b, l.arr[1], ({ struct L s2 = {6, 7, {8, 9, 10}}; s2; }).arr[2]);
  /* The lvalue itself. */
  ({ x; }) = 30;
  ({ x; })++;
  ({ ; x; }) += 10;
  int *px = &({ x; });
  ({ s; }).a = 5;
  ({ *p; }) *= 2;
  ({ ({ x; }); }) -= 1;
  ({ b.u3; }) = 9;
  ({ b.w40; })++;
  ({ b.s5; }) += 20;
  unsigned ru = (({ b.u3; }) = 13);
  int rs = (({ b.s5; }) = 17);
  ({ r; }) = 4;
  printf("%d %d %d %u %llu %d %u %d %d\n", x, *px, s.a, b.u3, (unsigned long long)b.w40, b.s5, ru, rs, r);
  /* A variably modified type name in the lvalue. */
  int n = 4;
  void *vp = a;
  ({ (*(int (*)[n])vp)[0]; }) = 40;
  int va = ({ (*(int (*)[n])vp)[1]; });
  printf("%d %d\n", a[0], va);
  /* Volatile reads in a loop, once each. */
  int tot = 0;
  for (int i = 0; i < 3; i++) tot += ({ vx; });
  ({ vx; });
  printf("%d\n", tot);
  return 0;
}
