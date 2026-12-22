/* A function declared with a qualified function type (`const FT f;`, which
   GCC reads as __attribute__((const)), #384): its designator decays, and
   its address points, to the qualified type, with the qualifiers of every
   declaration merged, also those of a declaration in a block, in the
   statement expression of a compound literal's `__typeof__` type name and
   in the operand of `sizeof`, as in GCC. (Not `volatile`, which GCC reads
   as __attribute__((noreturn)): it would not return from the calls.) */
#include <stdio.h>
typedef int FT(int);
int f(int x) { return x + 1; }
int g(int x) { return x * 2; }
int h(int x) { return x - 1; }
int k(int x) { return x + 4; }
const FT g;
struct S { int a; };
#define T(e, t) __builtin_types_compatible_p(__typeof__(e), t)
int main(void) {
  printf("%d %d %d\n", T(&f, FT *), T(&g, const FT *), T(g, const FT));
  printf("%d\n", T(&h, const FT *));
  { const FT h; }
  printf("%d\n", T(&h, const FT *));
  struct S s = (__typeof__(({ const FT f; (struct S){0}; }))){3};
  printf("%d %d\n", s.a, T(&f, const FT *));
  printf("%zu %d\n", sizeof(({ const FT k; 0; })), T((0, k), const FT *));
  return f(1) + g(2) + h(3) + k(0);
}
