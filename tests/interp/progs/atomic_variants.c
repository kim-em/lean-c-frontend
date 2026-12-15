/* Atomic structure types as GCC lays them out: one variant per qualifier
   set and typedef name (that of the type qualified), laid out when first
   formed (docs/AST.md, Atomic types). Formed while `struct S` is
   incomplete, a variant has its alignment, 4; formed after, the atomic
   one, 8. So `volatile _Atomic struct S` formed after the completion is
   8-aligned even though `_Atomic struct S` was formed before, while
   `AV` and `AC0` (formed before) are 4-aligned, and `const volatile A0` and
   `volatile AC0`, qualified typedef names, are new variants (8). The tag
   `Ω` is not ASCII. */
#include <stdio.h>
struct S;
typedef _Atomic struct S A0;
typedef volatile _Atomic struct S AV;
typedef const _Atomic struct S AC0;
struct Ω;
typedef _Atomic struct Ω AΩ;
/* `_Atomic(T)` forms the unqualified type too, before its qualifiers. */
struct S2;
typedef volatile _Atomic(struct S2) V2;
struct S { int a, b; };
struct Ω { int a, b; };
struct S2 { int a, b; };
struct V { char c; volatile _Atomic struct S v; };
struct W { char c; const volatile A0 v; };
struct X { char c; AV v; };
struct Y { char c; _Atomic struct S v; };
struct Z { char c; _Atomic const struct S v; };
struct Z2 { char c; const _Atomic volatile struct S v; };
struct Q { char c; volatile AC0 v; };
struct R { char c; AΩ v; _Atomic struct Ω w; };
AV gv = { 1, 2 };
A0 g0 = { 3, 4 };
int main(void) {
  printf("%zu %zu | %zu %zu %zu %zu %zu %zu %zu %zu\n", sizeof(A0), _Alignof(A0), sizeof(struct V),
    sizeof(struct W), sizeof(struct X), sizeof(struct Y), sizeof(struct Z), sizeof(struct Z2),
    sizeof(struct Q), sizeof(struct R));
  printf("%zu %zu\n", _Alignof(V2), _Alignof(_Atomic struct S2));
  struct S s = gv;
  g0 = s;
  struct S t = g0;
  printf("%d %d\n", t.a, t.b);
  return 0;
}
