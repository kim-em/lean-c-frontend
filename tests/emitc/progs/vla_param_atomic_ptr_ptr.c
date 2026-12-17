/* A parameter that points to an atomic pointer to a variable length
   array. GCC 14 drops the `_Atomic` from the composite type of such a
   parameter when a prototype precedes the definition (`int (**)[0]`), so
   that a later call with the address of an atomic pointer no longer
   compiles. The output declares such a function before its definition
   without a prototype, `int f();`, when nothing before the definition
   refers to it (#226). A function referred to earlier keeps its prototype
   (`k`, which the original declares with one, so that GCC gives it the
   same type in both; the output defines `callk` first, as it is
   declared first: a call through `(&k)`, whose null pointer argument a
   declaration without a prototype would leave an `int`). So does one whose
   composite type with an earlier prototype has more than its definition
   (`q2`, `int (*)[3]` for `int (*)[n]`), and one that its own parameters'
   declarators call (`self`). */
#include <stdio.h>
static int hits;
static int callk(void);
static int count(int n) { hits++; return n; }
int f(int n, int (*_Atomic *p)[count(n)]) { return sizeof **p / sizeof (**p)[0] + n; }
int g(int n, int (*_Atomic (*p)[2])[n]) { return (int)(sizeof ***p / sizeof (int)); }
int h(int n, int (*_Atomic *p)[n], int (*_Atomic *q)[n]) { return (*p == *q) + n; }
int k(int n, int (*_Atomic *p)[n]);
static int callk(void) { return (&k)(2, 0); }
int k(int n, int (*_Atomic *p)[n]) { return p ? 1 : n; }
int q2(int n, int (*_Atomic *p)[n], int (*q)[3]);
int q2(int n, int (*_Atomic *p)[n], int (*q)[n]) { return n + (q != 0); }
int self(int n, int (*_Atomic *p)[n]);
int self(int n, int (*_Atomic *p)[n ? (*(&self))(0, 0) : 2]) { return n + 1; }
int main(void) {
  int a[3];
  int (*_Atomic r)[3] = &a;
  int (*_Atomic rr[2])[3] = { &a, &a };
  printf("%d %d %d\n", f(3, &r), g(3, &rr), h(3, &r, &r));
  printf("%d\n", hits);
  printf("%d\n", callk());
  int b3[3];
  printf("%d %d\n", q2(3, 0, &b3), self(1, 0));
  return 0;
}
