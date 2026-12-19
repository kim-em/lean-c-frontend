/* Arrays of unknown size whose initialisers name them or declare things,
   and declarators whose parts declare things (#347 review). Each braced
   list is typed once, in source order, with the array in scope with its
   incomplete type, and each part of a declarator in source order. */
#include <stdio.h>

/* A tag defined in the initialiser completes the forward declaration in
   the same scope (not one of a scope of its own). */
struct S1;
typedef struct S1 T1;
int f1[] = { sizeof(struct S1 { int n; }), [_Generic((T1 *)0, struct S1 *: 1, default: 0)] = 12 };
int block_tag(void) {
  struct S2;
  typedef struct S2 T2;
  int a[] = { sizeof(struct S2 { int n; }), [_Generic((T2 *)0, struct S2 *: 1, default: 0)] = 12 };
  return (int)(sizeof a / sizeof a[0]) * 100 + a[1] + (int)(sizeof f1 / sizeof f1[0]) * 1000 + f1[1] * 10000;
}

/* The array is incomplete throughout its initialiser: `&a` is a pointer to
   an array of unknown size, compatible with `char (*)[3]`. */
char g2[] = { [sizeof g2[0]] = _Generic(&g2, char (*)[3]: 1, default: 0) };
int incomplete_view(void) {
  char a[] = { [sizeof a[0]] = _Generic(&a, char (*)[3]: 1, default: 0) };
  static char s[] = { [sizeof s[0]] = _Generic(&s, char (*)[3]: 1, default: 0) };
  char (*p)[] = &a;
  return a[1] * 1000 + s[1] * 100 + g2[1] * 10 + (int)sizeof a + (*p)[1] * 10000;
}

/* Its declared alignment, which `__alignof__` reads, in the initialiser. */
_Alignas(16) char a3[1];
int alignment(void) {
  _Alignas(16) char a3[] = { [__alignof__(a3)] = 1 };
  static _Alignas(32) char s3[] = { [__alignof__(s3)] = 1 };
  return (int)sizeof a3 * 100 + (int)sizeof s3;
}

/* A pointer's attribute is typed before the array size after it. */
enum { N4 = 8 };
int pointer_attr(void) {
  char (* __attribute__((aligned(N4))) p[sizeof(enum { N4 = 16 })])[1];
  return (int)sizeof p * 100 + (int)__alignof__(p[0]) * 10 + (N4 == 16);
}

/* The sizes after a function declarator's parameters, in source order. */
enum { N5 = 1 };
int function_suffix(void) {
  int (*f(void))[sizeof(enum { N5 = 2 })][N5];
  int (*h(void))[sizeof(char[sizeof(enum { M5 = 3 })][M5])];
  return (int)sizeof *f() * 100 + (int)sizeof *h();
}

/* Nested arrays of unknown size, each with a designator: each list is
   typed once (it was typed twice per level). */
int nested(void) {
  int a[] = { ({ int b[] = { ({ int c[] = { ({ int d[] = { 4, [2] = 5 }; (int)(sizeof d / sizeof d[0]); }), [3] = 6 };
                                   (int)(sizeof c / sizeof c[0]); }), [1] = 7 };
                 b[0] * 10 + (int)(sizeof b / sizeof b[0]); }), [4] = 8 };
  int (*q)[2] = &(int[]){ [1] = 3, [0] = 2 };
  return a[0] * 10 + (int)(sizeof a / sizeof a[0]) + (*q)[0] * 1000 + (*q)[1] * 10000;
}

int main(void) {
  printf("%d %d %d %d %d %d\n", block_tag(), incomplete_view(), alignment(), pointer_attr(),
         function_suffix(), nested());
  return (block_tag() + incomplete_view() + alignment() + pointer_attr() + function_suffix() + nested()) & 0xff;
}
