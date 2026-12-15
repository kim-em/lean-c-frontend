/* `_Atomic` of structures and unions while they are incomplete: as GCC
   lays them out, such an atomic type has the base's own size and
   alignment once the base is completed (8 and 4 for `struct S`, where an
   atomic type formed after the completion, as `_Atomic struct T`, is
   8-aligned), and so does the same atomic type formed later (docs/AST.md,
   Atomic types). Objects that are not lock-free on these grounds (8 bytes,
   4-aligned) go through libatomic. */
#include <stdio.h>
#include <stdatomic.h>
struct S;
typedef _Atomic struct S AS;
extern _Atomic struct S gs;
_Atomic struct S *gp;
struct W { char c; _Atomic struct V *p; };
union X;
typedef _Atomic union X AX;
struct S { int a, b; };
struct T { int a, b; };
struct V { char c[16]; };
union X { double d; int i; };
struct M { char c; AS s; _Atomic struct T t; };
_Atomic struct S gs = { 1, 2 };
AX gx;
struct V vv = { "abcdefghijklmno" };
static void show(const char *n, size_t s, size_t a) { printf("%s %zu %zu\n", n, s, a); }
int main(void) {
  show("AS", sizeof(AS), _Alignof(AS));
  show("_Atomic struct S", sizeof(_Atomic struct S), _Alignof(_Atomic struct S));
  show("_Atomic struct T", sizeof(_Atomic struct T), _Alignof(_Atomic struct T));
  show("struct M", sizeof(struct M), _Alignof(struct M));
  show("M.t", __builtin_offsetof(struct M, t), 0);
  show("_Atomic struct V", sizeof(*((struct W *)0)->p), _Alignof(__typeof__(*((struct W *)0)->p)));
  show("AX", sizeof(AX), _Alignof(AX));
  gp = &gs;
  struct S v = *gp;
  struct S w = { v.b, v.a };
  *gp = w;
  struct S r = atomic_exchange(gp, v);
  struct S now = gs;
  printf("%d %d %d %d %d %d\n", v.a, v.b, r.a, r.b, now.a, now.b);
  struct W ww = { 'w', (_Atomic struct V *)&vv };
  struct V got = *ww.p;
  printf("%s\n", got.c);
  union X u = { .i = 42 };
  gx = u;
  union X back = gx;
  printf("%d\n", back.i);
  return 0;
}
