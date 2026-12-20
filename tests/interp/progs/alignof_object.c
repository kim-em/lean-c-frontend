/* GNU __alignof__ of an lvalue is the alignment of the declaration it
   designates, through the indirections GCC 14 folds (#356): *&x, (&x)[0]
   and *(&x + 1 - 1) are x, whose redeclarations, assembler names and
   block-scope declarations count as for x itself; a member is its own
   alignment; an indirection that does not fold has the larger of its
   type's alignment and that of the pointer its operand converts; a value
   has the aligned type GCC gives it, as for (0, t16) and -t16. GCC
   prints the same values. The block-scope declaration of a4 without
   aligned in g gives it its type's alignment from there on, at file scope
   too, as in GCC. */
#include <stdio.h>
#define P(e) printf("%-24s %zu\n", #e, (size_t)__alignof__(e))
long a4 __attribute__((aligned(4))) = 4;
long a16 __attribute__((aligned(16))) = 16;
_Alignas(32) long g32;
typedef long L16 __attribute__((aligned(16)));
typedef long L32 __attribute__((aligned(32)));
L32 o64 __attribute__((aligned(64)));
L16 t16;
L16 *pt = &t16;
long *pl = &a16;
struct S { char c; long m; int arr[4]; };
struct S s16 __attribute__((aligned(16)));
struct S sarr16[3] __attribute__((aligned(16)));
struct SM { char c; long m __attribute__((aligned(32))); } sm, *psm = &sm;
struct SP { char c; long m; } __attribute__((packed)) sp;
long arr16[4] __attribute__((aligned(16)));
long arr4[4] __attribute__((aligned(4)));
long m2[2][3] __attribute__((aligned(32)));
extern long r1;
long r1 __attribute__((aligned(16)));
long r5 __attribute__((aligned(4)));
long q5(void) { return __alignof__(*&r5); }
extern long r5;
extern long x1 __asm__("lcf_alignof_sym") __attribute__((aligned(16)));
extern long x2 __asm__("lcf_alignof_sym");
long x1;
int f(void) { return 1; }
typedef short S16 __attribute__((aligned(16)));
typedef int I16 __attribute__((aligned(16)));
S16 s16v; I16 i16; long g8; struct T { L16 m; } st;
typedef struct S SA __attribute__((aligned(32)));
SA sa;
long h(void) { return 2; }
void g(int n) {
  long l4 __attribute__((aligned(4))) = 1;
  _Alignas(64) char lc = 2;
  static long sl32 __attribute__((aligned(32)));
  extern long a4;
  long vla32[n] __attribute__((aligned(32)));
  vla32[0] = l4 + lc;
  P(*&l4); P(*&lc); P(*&sl32); P(*&a4); P(*&vla32); P(vla32[0]);
  P(*(char *)(long (*)[n])&vla32);
  printf("%ld\n", vla32[0]);
}
int main(void) {
  int i = 1;
  P(a4); P(*&a4); P((&a4)[0]); P(*(&a4 + 0)); P(*&*&a4);
  P(*&a16); P(0[&a16]); P(*(&a16 + 1 - 1)); P((&a16 + 1)[-1]); P((&a16)[i]);
  P(*&g32); P(*&o64); P(*&s16); P((&s16)[0]); P(*&arr16); P(*&arr4); P(*&m2);
  P(s16.m); P((*&s16).m); P(*&sm.m); P(psm->m); P(*&psm->m); P((0, sm).m);
  P(sp.m); P(*&sp.m);
  P(arr16[0]); P(*arr16); P(*&arr16[0]); P(**&arr16); P(sarr16[1]); P(m2[0]); P((*&m2)[0]);
  P(*(&a16 + 1)); P(*pl); P(*pt); P(*(char *)pt); P(*(long *)pt); P(*(char *)pl);
  P(*(int *)&a4); P(*(char *)&g32); P(*(long *)&o64); P(*(const long *)&a16);
  P(*(L16 *)&a4); P(*(char *)&sm.m); P(*(char *)(pt + i)); P(((char *)pt)[0]);
  P(((char *)pt)[1]); P(*((char *)pt + 1 - 1)); P(*(char *)(long)pt);
  P((long)a16); P((0, a16)); P((struct S){0}); P("abc");
  P(f); P(*&f); P(*f);
  P(*((char *)(pt + 1) - 16)); P(*(char *)((char *)(pt + 1) - 16)); P(*(char *)(arr16 + 1));
  P(*(char *)&arr16[1]); P(*(char *)(long *)0); P(*(char *)(0, &a16)); P(*(char *)(0, pt));
  P(*(char *)__builtin_expect((long)pt, 0)); P(t16 << i); P(i << t16); P(pl + t16);
  P(__extension__ ({ t16 = 1; }));
  P((0, t16)); P((0, *pt)); P((0, st.m)); P((0, (L16){0})); P((0, sa)); P(sa = sa);
  P(-t16); P(~t16); P(-s16v); P(-i16); P(t16 = 1); P(t16++); P(s16v++); P(g8 = t16);
  P((L16)g8); P(t16 == 1); P(!t16); P(t16 + 1.0); P(s16v + 1); P(h());
  P(*&r1); P(q5()); P(*&r5); P(*&x1); P(*&x2);
  printf("%ld\n", q5());
  g(3);
  return (int)(a4 + a16 + *pl + *pt + x1 - 36);
}
