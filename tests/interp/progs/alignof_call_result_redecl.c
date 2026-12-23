/* The alignment of the value of a call of a function whose declarations
   give its result different alignments (#548), as GCC 14 gives it
   (black-box tests): that of the first declaration of the chain the
   visible one composes with, whose result type GCC keeps, whether its
   alignment comes from an aligned typedef or from an `aligned` at the
   start of a parenthesised declarator (#543); a block-scope declaration
   that is no longer visible gives a later one nothing, and one that hides
   the earlier declarations behind an object starts a chain of its own.
   For a function with internal linkage GCC keeps the latest declaration's
   result type instead (`static L f5(void); static long f5(void)` is 8).
   The declarations are those visible at the call, also in a statement
   expression whose block ends before `__alignof__` does (Codex review). A
   definition without the alignment returns the first declaration's
   result type (`int (__attribute__((aligned(32))) *f(void)); int *f(void)
   { ... }` returns a pointer to an `int` aligned to 32, which was an
   internal error). The values of type `int` aligned to 32 are stored in an
   `int` before they are passed to printf: an over-aligned variadic
   argument is an internal compiler error of GCC 15 for AArch64 (in
   aarch64_function_arg_alignment), even through a cast to `int`. */
#include <stdio.h>
typedef long L __attribute__((aligned(32)));
typedef int I __attribute__((aligned(16)));

L f1(void);
long f1(void) { return 1; }
long f2(void);
L f2(void) { return 2; }
int (__attribute__((aligned(32))) f3(void));
int f3(void);
int f3(void) { return 3; }
int f4(void);
int (__attribute__((aligned(32))) f4(void));
int f4(void) { return 4; }
static L f5(void);
static long f5(void) { return 5; }
static long f12(void);
static L f12(void) { return 12; }
static long f13(void) { return 13; }
int (__attribute__((aligned(32))) *f6(void));
int *f6(void) { static int x = 6; return &x; }
I *f7(void);
int *f7(void) { static int x = 7; int *q = &x; return q; }
int *f8(void) { static int x = 8; return &x; }
I *f8(void);

void g(void) {
  L f9(void);
  printf("f9 in g: %zu\n", __alignof__(f9()));
}
long f9(void);
long f9(void) { return 9; }

long f10(void) { return 10; }
void h(void) {
  { L f10(void); printf("f10 in h: %zu\n", __alignof__(f10())); }
  printf("f10 after: %zu\n", __alignof__(f10()));
}

L f11(void);
long f11(void) { return 11; }
void k(void) {
  long f11(void);
  printf("f11 in k: %zu\n", __alignof__(f11()));
  {
    int f11 = 0;
    {
      extern long f11(void);
      printf("f11 hidden: %zu\n", __alignof__(f11()));
    }
    (void)f11;
  }
}

int main(void) {
  printf("f1: %zu %ld\n", __alignof__(f1()), f1());
  printf("f2: %zu %ld\n", __alignof__(f2()), f2());
  int v3 = f3();
  printf("f3: %zu %d\n", __alignof__(f3()), v3);
  printf("f4: %zu %d\n", __alignof__(f4()), f4());
  printf("f5: %zu %ld\n", __alignof__((f5)()), f5());
  int v6 = *f6();
  printf("f6: %zu %zu %d\n", __alignof__(*f6()), __alignof__(f6()), v6);
  printf("f7: %zu %d\n", __alignof__(*f7()), *f7());
  printf("f8: %zu %d\n", __alignof__(*f8()), *f8());
  printf("f12: %zu %ld\n", __alignof__(f12()), f12());
  printf("f13: %zu %zu %ld\n", __alignof__(({ L f13(void); f13(); })), __alignof__(f13()), f13());
  g();
  printf("f9: %zu %ld\n", __alignof__(f9()), f9());
  h();
  k();
  return 0;
}
