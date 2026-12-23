/* The aligned types of an object or function with internal linkage whose
   declarations differ in them (#550), as GCC 14 (x86-64) and GCC 15
   (AArch64) give them (black-box tests): GCC keeps the latest
   declaration's type there, at every depth (`static L *p; static long
   *p;` gives `__alignof__ (*p)` 8, with an aligned typedef `L`), also
   through `extern` (which keeps the internal linkage) and through a
   block-scope `extern`, in its block only; for external linkage it keeps
   the first's (`L *e; long *e;` gives 16). The object's own alignment is
   the largest its declarations give it (`__alignof__ (v)` is 16 either
   way), but a read of it has the latest type (`(0, v)`). The uses before
   a redeclaration keep the type they were made with. */
#include <stdio.h>
typedef long L __attribute__((aligned(16)));
typedef struct { long a, b; } S;
typedef S M __attribute__((aligned(16)));

static long xx;

static L *p1; static long *p1;
static long *p2; static L *p2;
static L *p3; extern long *p3;
static long *p4; extern L *p4;
L *e1; long *e1;
long *e2; L *e2;
extern L *e3; extern long *e3;
static L v1; static long v1;
static long v2; static L v2;
static M a1[2]; static S a1[2];
static S a2[2]; static M a2[];
static M *a3[2]; static S *a3[2];
static L *f1(void) { return &xx; }
static long *f1(void);
static long *f2(void) { return &xx; }
static L *f2(void);
static long *f3(void);
static L *f3(void) { return &xx; }
extern L *f4(void);
extern long *f4(void);
L *f4(void) { return &xx; }
static L (*pf1)(void); static long (*pf1)(void);
static L *b1;
static long *b2;
static long *u1;
static int before = __alignof__ (*u1);
static L *u1;

static int h1(void) { extern long *b1; return __alignof__ (*b1); }
static int h2(void) { extern L *b2; return __alignof__ (*b2); }
static int h3(void) { extern long *f3(void); return __alignof__ (*f3 ()); }

int main(void) {
  printf("%d %d %d %d\n", (int)__alignof__ (*p1), (int)__alignof__ (*p2),
         (int)__alignof__ (*p3), (int)__alignof__ (*p4));
  printf("%d %d %d\n", (int)__alignof__ (*e1), (int)__alignof__ (*e2), (int)__alignof__ (*e3));
  printf("%d %d %d %d\n", (int)__alignof__ (v1), (int)__alignof__ (v2),
         (int)__alignof__ ((0, v1)), (int)__alignof__ ((0, v2)));
  printf("%d %d %d\n", (int)__alignof__ (a1[0]), (int)__alignof__ (a2[0]), (int)__alignof__ (*a3[0]));
  printf("%d %d %d %d\n", (int)__alignof__ (*f1 ()), (int)__alignof__ (*f2 ()),
         (int)__alignof__ (*f3 ()), (int)__alignof__ (*f4 ()));
  printf("%d %d %d\n", h1 (), h2 (), h3 ());
  printf("%d %d %d %d\n", (int)__alignof__ (*b1), (int)__alignof__ (*b2), before,
         (int)__alignof__ (*u1));
  printf("%d %d %d\n", (int)(*f1 () == 0), (int)(pf1 == 0), (int)(p1 == 0));
  return 0;
}
