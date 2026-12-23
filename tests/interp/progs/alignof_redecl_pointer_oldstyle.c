/* Redeclarations whose types differ in aligned types, as GCC 14 (x86-64)
   and GCC 15 (AArch64) merge them (black-box tests; Codex review of
   #550): two pointer types that differ make a pointer type of GCC's own,
   without an alignment, whatever the linkage (`static long *p; static P
   p;` gives `__alignof__ ((0, p))` 8, with `typedef long *P
   __attribute__((aligned(32)))`, as do `P e; long *e;` and two such
   typedefs; the same `P` twice keeps 32), also below a pointer (`static
   long **n; static P *n;` gives `__alignof__ (*n)` 8) and for a call's
   result (`P f (void); long *f (void);`). The object's own alignment is
   the largest its declarations give it. An old-style definition (without
   a prototype) of a function with internal linkage keeps the prior
   declaration's aligned types, where a declaration or a prototyped
   definition has its own (`static L *g (void); static long *g () {...}`
   gives `__alignof__ (*g ())` 16). A statement expression in an ignored
   attribute's argument before a tag declares what it declares (`extern
   long x;`, which a later `long x;` completes). */
#include <stdio.h>
typedef long *P __attribute__((aligned(32)));
typedef long *P2 __attribute__((aligned(32)));
typedef long L __attribute__((aligned(16)));

static long *s1; static P s1;
static P s2; static long *s2;
static P s3; static P s3;
static P s4; static P2 s4;
long *e1; P e1;
P e2; long *e2;
P e3; P2 e3;
static P *n1; static long **n1;
static long **n2; static P *n2;
P f1(void); long *f1(void);
static long *f2(void); static P f2(void);
P f3(void); P f3(void);
static P f4(void); static long *f4() { return 0; }
P f1(void) { return 0; }
P f3(void) { return 0; }
static P f2(void) { return 0; }

static long xx;
static L *g1(void);
static long *g1() { return &xx; }
static L *g2(void);
static long *g2(void) { return &xx; }
static L g3(void);
static long g3() { return 1; }
static long *g4(int);
static L *g4(x) int x; { return x ? &xx : 0; }

void k(void) { struct __attribute__((hot(({ extern long x; 1; })))) T *t = 0; (void)t; }
long x = 5;

int main(void) {
  printf("%d %d %d %d\n", (int)__alignof__ ((0, s1)), (int)__alignof__ ((0, s2)),
         (int)__alignof__ ((0, s3)), (int)__alignof__ ((0, s4)));
  printf("%d %d %d\n", (int)__alignof__ ((0, e1)), (int)__alignof__ ((0, e2)), (int)__alignof__ ((0, e3)));
  printf("%d %d %d %d\n", (int)__alignof__ (*n1), (int)__alignof__ (*n2), (int)__alignof__ (s1),
         (int)__alignof__ (e2));
  printf("%d %d %d %d\n", (int)__alignof__ (f1 ()), (int)__alignof__ (f2 ()), (int)__alignof__ (f3 ()),
         (int)__alignof__ (f4 ()));
  printf("%d %d %d %d\n", (int)__alignof__ (*g1 ()), (int)__alignof__ (*g2 ()), (int)__alignof__ (g3 ()),
         (int)__alignof__ (*g4 (1)));
  printf("%d %d %ld\n", (int)(f1 () == 0), (int)(*g1 () == 0), x);
  k ();
  return 0;
}
