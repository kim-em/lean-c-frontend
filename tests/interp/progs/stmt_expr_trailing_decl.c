/* The value of a GNU statement expression is that of its last item other
   than a null statement, a pragma, a static assertion or a declaration
   that makes no statement, as in GCC 14 (#447, #392): a typedef name of a
   type that is not variably modified, a tag, a function, an object with
   linkage, and a declaration without declarators whose specifiers
   evaluate nothing come after the value (`({ 1L; typedef int T; })` is a
   `long`). An object without linkage (automatic or static), a typedef name
   of a variably modified type, or a declaration without declarators whose
   specifiers evaluate something, after it, leaves the statement expression
   without a value, and the expression a statement before it, evaluated in
   order. */
#include <stdio.h>
static int calls;
static int f(int v) { calls = calls * 10 + v; return v; }
int main(void) {
  int n = 4, x = 1;
  /* Skipped: the value is the expression's. */
  long a = ({ f(1); (long)x + 1; typedef int T; });
  long b = ({ (long)f(2); struct S; union U; enum E { E0 = 7 }; });
  long c = ({ (long)f(3); int g(int a[n++]); extern int ex; });
  long d = ({ f(4) + 10L; typedef int F(void); F h; int; });
  long e = ({ 5L; typedef struct { int m; } TS; typedef TS TS2; __typeof__(int[3]); });
  long sz = sizeof (({ 1L; typedef int T2; struct S2 { char c[3]; }; }));
  long sz2 = sizeof (({ (char)1; extern int ex2[]; }));
  printf("%ld %ld %ld %ld %ld %ld %ld n=%d calls=%d\n", a, b, c, d, e, sz, sz2, n, calls);
  /* Not skipped: the statement expression is `void`, its expressions
     evaluated in order. */
  calls = 0;
  ({ f(1); int y = f(2); y; f(3); int z; });
  ({ f(4); static int s; });
  ({ f(5); typedef int VT[n++]; });
  ({ f(6); __typeof__(int[n++]); });
  ({ f(7); typedef int (*VP)[n]; extern int ex3; });
  printf("n=%d calls=%d\n", n, calls);
  printf("%d %d %d %d\n", (int)sizeof (({ 1L; int y; })), (int)sizeof (({ 1L; static int s2; })),
         (int)sizeof (({ 1L; typedef int VT2[n]; })), (int)sizeof (({ 1L; __typeof__(int (*)[n]); })));
  /* A labelled value, followed by declarations that are skipped or not. */
  calls = 0;
  long l1 = ({ L1: f(8) + 0L; typedef int T3; });
  ({ L2: f(9); int w; });
  printf("%ld calls=%d\n", l1, calls);
  /* The value is not an lvalue (GCC: "lvalue required"), so a struct is
     copied. */
  struct P { int m; } p = { 3 };
  int pm = ({ p; struct Q; }).m;
  printf("%d\n", pm);
  /* A declaration that declares nothing does not: the statement
     expression is the lvalue. */
  int z = 1;
  ({ z; int; }) = 2;
  ({ const long; z; }) += 3;
  printf("%d\n", z);
  return 0;
}
