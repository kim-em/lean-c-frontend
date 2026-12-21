/* GNU __alignof__ through the decay of an array of an aligned array type
   (#459), with `typedef long A16[2] __attribute__((aligned(16)))`: an
   indirection of the array decayed (`*a`, `*s.m`, `*(char *)a`, `*(a +
   0)`) has the alignment of the array's type, 16, though the pointer has
   type `long *`; a subscript of an array (`a[0]`, `(*pa)[0]`, `s.m[0]`)
   has its element type's, 8, as does any subscript of an array
   (`(*(char (*)[8])p)[0]` is 1 for `long *p`), where `**pa` is 16. An
   element of a pointer (`(&s16)[0]`) is an indirection. The operands are
   not evaluated. */
#include <stdio.h>
typedef long A16[2] __attribute__((aligned(16)));
A16 a, *pa = &a;
struct S { A16 m; } s, *ps = &s;
typedef A16 B16[2];
B16 bb;
extern A16 ea;
A16 ea;
long x[2], *p = x;
_Alignas(32) long v;
_Alignas(32) long z[4];
_Alignas(16) char ca16[8];
struct L { long l; } sl;
_Alignas(32) struct L sl32;
int i;
#define P(e) printf("%-36s %zu\n", #e, __alignof__(e))
int main(void) {
  P(*a); P(*(a)); P(*s.m); P(*ps->m); P(*ea); P(*bb); P(**bb); P(*bb[0]); P(bb[0]);
  P(*(a + 0)); P(*(a + 2 - 2)); P(*(s.m + 0)); P(*(long *)a); P(*(char *)a);
  P(*(char *)(a + 0)); P(*(char *)s.m); P(*(char *)ps->m); P(*(char *)ea); P(*(char *)&*a);
  P(*(char *)&*s.m); P(*&*a); P(**pa); P(*pa[0]); P(*(*pa + 0)); P(*(char *)*pa);
  P(*(char *)pa[0]); P(*(char *)(*pa + 0));
  P(a[0]); P(a[1]); P(a[i]); P(0[a]); P(*(a + 1)); P(*(a + i)); P(*&a[0]); P((*pa)[0]);
  P((*pa)[1]); P(pa[0][0]); P(pa[0][i]); P(s.m[0]); P(ps->m[0]); P(ea[0]); P(bb[0][0]);
  P(*(char *)(a + 1)); P(*(char *)&a[0]); P(*(char *)&a[1]); P(*(char *)&(*pa)[0]);
  P(*(char *)&s.m[0]); P(*(char *)(&s.m[0] + 0)); P(*(*pa + 1)); P(*(0, a)); P(*(i++, a));
  P(*({ a; })); P(a); P(*pa); P(s.m);
  P((*(long (*)[1])&v)[0]); P((*(char (*)[8])p)[0]); P((*(char (*)[8])p)[i]);
  P((*(char (*)[8])&v)[0]); P(*(*(char (*)[8])&v)); P(*(char *)z); P(*z); P(z[0]);
  P(*(char *)ca16); P(*ca16); P(ca16[0]); P(*(long *)ca16); P((&sl)[0]); P((&sl32)[0]);
  printf("%d\n", i);
  return 0;
}
