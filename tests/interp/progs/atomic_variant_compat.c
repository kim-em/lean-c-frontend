/* Atomic versions of one structure with different alignments are
   compatible, as in GCC (docs/AST.md, Atomic types): `_Atomic struct S`
   formed while `S` is incomplete has its alignment, 4, and `volatile
   _Atomic struct S` formed after the completion the atomic one, 8. Pointers
   to the two are assigned, passed, compared and joined by `?:`, whose
   result points to the `volatile` variant GCC keeps (8-aligned). The
   composite of `?:` is the variant without a typedef name, an existing one
   reused: `tp`, through the typedef `T`, and `cq`, both formed before the
   completion, give the early `const` one (4-aligned). */
#include <stdio.h>

struct S;
typedef struct S T;
_Atomic T *tp;
const _Atomic struct S *cq;
_Atomic struct S *pe;
void f();
extern _Atomic struct S ge;
struct S { int a, b; };
volatile _Atomic struct S *pl;
void f(volatile _Atomic struct S *p) { (void)p; }
_Atomic struct S ge;
volatile _Atomic struct S gl;

int main(void) {
  pl = pe;
  pe = (_Atomic struct S *)pl;
  pl = &ge;
  f(pl);
  f(pe);
  int r = (pe == pl);
  __typeof__(1 ? pe : pl) q = pl;
  __typeof__(1 ? pl : pe) q2 = pl;
  printf("%d %d %d %d %d %d %d\n", r, (int)__alignof__(ge), (int)__alignof__(*q),
         (int)__alignof__(*pe), (int)__alignof__(*pl), (int)__alignof__(gl),
         (int)__alignof__(*q2));
  struct S v = {1, 2};
  *pl = v;
  pe = &ge;
  struct S w = *(q == pl ? pe : pl);
  printf("%d %d\n", w.a, w.b);
  printf("%d %d\n", (int)__alignof__(*(1 ? tp : cq)), (int)__alignof__(*(1 ? cq : tp)));
  return 0;
}
