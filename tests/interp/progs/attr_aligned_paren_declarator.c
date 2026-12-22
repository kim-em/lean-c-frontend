/* An `aligned` attribute at the start of a parenthesised declarator
   (#543), as GCC 14 and 11 (also 13 and 15) apply it. When the
   parentheses hold just the declared name (in more parentheses too), it
   applies to the entity, but not to a function, which GCC leaves as it
   was: `void (__attribute__((aligned(32))) g)(void)` gives `__alignof__
   (g)` 1, and an `aligned (4)` elsewhere on it, after the declarator, in
   the specifiers or on another declaration, gives 4; at block scope too.
   Otherwise it applies to the type the declarator derives from, as a
   typedef's `aligned` does (the last one wins, and it may lower an aligned
   typedef's alignment to its type's own): `int (__attribute__((aligned(32)))
   *p)` is a pointer to an `int` aligned to 32, `__alignof__ (p)` 8 and
   `__alignof__ (*p)` 32; `int (__attribute__((aligned(32))) *f(void))`
   returns one, and `f` is 1. On a function type (`void
   (__attribute__((aligned(32))) *fp)(void)`) it changes nothing. */
#include <stdio.h>
typedef int I32 __attribute__((aligned(32)));
typedef void F(void);
void (__attribute__((aligned(32))) g1)(void);
void (__attribute__((aligned)) g2)(void);
void ((__attribute__((aligned(32))) g3))(void);
void (__attribute__((aligned(32))) (g4))(void);
void ((__attribute__((aligned(32))) g5)(void));
void (__attribute__((aligned(32))) g6)(void) __attribute__((aligned(4)));
void (__attribute__((aligned(32))) g7)(void);
void g7(void) __attribute__((aligned(4)));
__attribute__((aligned(4))) void (__attribute__((aligned(32))) g8)(void);
void (__attribute__((aligned(32))) g9)(void), h9(void) __attribute__((aligned(16)));
void (__attribute__((aligned(32))) g10)(void);
void g10(void) __attribute__((aligned(64)));
F (__attribute__((aligned(32))) g11);
typedef void (__attribute__((aligned(32))) FA)(void);
FA g12;
void (__attribute__((aligned(32))) g13)(void) {}
int (__attribute__((aligned(32))) x1);
int (__attribute__((aligned(32))) x2)[2];
int ((__attribute__((aligned(32))) x3))[2];
int (__attribute__((aligned(32))) (x4))[2];
int (__attribute__((aligned(32))) *p1);
int (__attribute__((aligned(32))) *p2)[2];
int (__attribute__((aligned(32))) **p3);
int (__attribute__((aligned(32))) (*p4));
int ((__attribute__((aligned(32))) *p5));
int (__attribute__((aligned(32))) *p6), *p7, x5;
int (__attribute__((aligned(8))) __attribute__((aligned(32))) *p8);
int (__attribute__((aligned(32), aligned(8))) *p9);
I32 (__attribute__((aligned(8))) *p10);
I32 (__attribute__((aligned(4))) *p11);
int (__attribute__((aligned)) *p12);
char (__attribute__((aligned(32))) *p13);
const int (__attribute__((aligned(32))) *p14);
int (__attribute__((aligned(32))) *const p15);
int (__attribute__((aligned(32))) *pa[2]);
struct S { int a; };
struct S (__attribute__((aligned(32))) *ps);
struct T { char c; int (__attribute__((aligned(32))) *m); int (__attribute__((aligned(32))) n); } t;
typedef int (__attribute__((aligned(32))) *PT);
void (__attribute__((aligned(32))) *fp1)(void);
void (__attribute__((aligned(32))) (*fp2))(void);
void (__attribute__((aligned(32))) *fpa[2])(void);
int (__attribute__((aligned(32))) (*pf)(void));
int (__attribute__((aligned(32))) f1(void));
int f1(void) { return 3; }
int (__attribute__((aligned(32))) *p16);
int *p16;
int *q1;
#define P(e) printf("%-48s %zu\n", #e, (size_t)(e))
int main(void) {
  P(__alignof__(g1)); P(__alignof__(*g1) + __alignof__(*&g1)); P(__alignof__(*(g1 + 0)));
  P(__alignof__(g2)); P(__alignof__(g3)); P(__alignof__(g4)); P(__alignof__(g5));
  P(__alignof__(g6)); P(__alignof__(g7)); P(__alignof__(g8));
  P(__alignof__(g9)); P(__alignof__(h9)); P(__alignof__(g10)); P(__alignof__(g11));
  P(__alignof__(g12)); P(__alignof__(g13)); P(sizeof(char[__alignof__(g1)]));
  P(__alignof__(__typeof__(g1)));
  {
    void (__attribute__((aligned(32))) gb)(void);
    int (__attribute__((aligned(32))) xb) = 0;
    int (__attribute__((aligned(32))) *pb) = 0;
    P(__alignof__(gb)); P(__alignof__(xb)); P(__alignof__(pb)); P(__alignof__(*pb));
  }
  P(__alignof__(x1)); P(__alignof__(x2)); P(__alignof__(x3)); P(__alignof__(x4));
  P(__alignof__(x2[0]));
  P(__alignof__(p1)); P(__alignof__(*p1)); P(sizeof(*p1)); P(__alignof__(p2)); P(__alignof__(*p2));
  P(__alignof__((*p2)[1])); P(__alignof__(p3)); P(__alignof__(*p3)); P(__alignof__(**p3));
  P(__alignof__(p4)); P(__alignof__(*p4)); P(__alignof__(p5)); P(__alignof__(*p5));
  P(__alignof__(*p6)); P(__alignof__(*p7)); P(__alignof__(x5));
  P(__alignof__(*p8)); P(__alignof__(*p9)); P(__alignof__(*p10)); P(__alignof__(*p11));
  P(__alignof__(*p12)); P(__alignof__(p13[1])); P(__alignof__(*p14)); P(__alignof__(*p15));
  P(__alignof__(pa)); P(__alignof__(*pa[0])); P(__alignof__(*ps)); P(__alignof__(ps->a));
  P(sizeof(struct T)); P(__alignof__(t.m)); P(__alignof__(*t.m)); P(__alignof__(t.n));
  P(__alignof__(PT)); P(__alignof__(*(PT)0)); P(__alignof__(__typeof__(*p1)));
  P(sizeof(int (__attribute__((aligned(32))) *[3])));
  P(__alignof__(*(int (__attribute__((aligned(16))) *))q1));
  P(__alignof__(fp1)); P(__alignof__(*fp1)); P(sizeof(*fp1)); P(__alignof__(fp2));
  P(__alignof__(fpa)); P(__alignof__(pf)); P(__alignof__(f1)); P(f1());
  P(__alignof__(*p16));
  P(_Generic(p1, int *: 1, default: 2)); P(_Generic(fp1, void (*)(void): 1, default: 2));
  p1 = q1; q1 = p1;
  return p1 != q1;
}
