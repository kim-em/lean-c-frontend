/* Declarations are in scope from their declaration on (C17 6.2.1p4, p7),
   in source order, wherever the frontend types the construct out of order
   or more than once (#347). */
#include <stdio.h>
#include <stddef.h>

enum { N = 1, M = 1 };

/* 1. Array dimensions, typed left to right; through parentheses too. */
int dims(void) {
  int a = (int)sizeof(char[sizeof(enum { N = 2 })][N]);
  char (*p)[sizeof(enum { M = 3 })][M] = 0;
  return a * 100 + (int)sizeof *p;
}

/* 2. The length of an array of unknown size, from an initialiser whose
   designator names a constant an earlier value declares. */
static int arr2[] = { sizeof(enum { N2 = 2 }), [N2] = 9 };
int len2(void) {
  int b[] = { [sizeof((enum { M2 = 2 }){ 0 })] = 1, [M2] = 2 };
  return (int)(sizeof arr2 / sizeof arr2[0]) * 10 + (int)(sizeof b / sizeof b[0]);
}

/* 3. A compound literal's type under __typeof__, in the type name of a
   compound literal taken as a braced list. */
struct T3 { int a; } v3 = (__typeof__((struct T3){ sizeof(enum { K3 = 5 }) })){ K3 };
int typeof_literal(void) {
  struct U3 { int a; } w = (__typeof__((struct U3){ sizeof(enum { L3 = 6 }) })){ L3 };
  return v3.a * 10 + w.a + K3 + L3;
}

/* 4. An attribute argument before a tag body sees the constants declared
   before it, not the tag's own. */
enum { A4 = 8 };
int attribute_arg(void) {
  typedef __attribute__((aligned(A4))) enum { A4 = 16 } T;
  struct S { char c; T t; };
  return (int)offsetof(struct S, t) * 100 + A4;
}

/* 5. An array's own identifier is in scope in its initialiser. */
int g5[] = { [sizeof g5[0]] = 1, 2 };
int own_name(void) {
  int a5[4];
  {
    static char a5[] = { [sizeof a5[0]] = 1 };
    char b5[] = { [sizeof b5[0]] = 1 };
    return (int)sizeof a5 * 100 + (int)sizeof b5 * 10 + (int)(sizeof g5 / sizeof g5[0]);
  }
}

/* 6. An enumerator of an attributed enum in one dimension, named in the
   next. */
int attributed_enum(void) {
  static unsigned long x6 = sizeof(char[sizeof(enum __attribute__((packed, unused)) { N = 2 })][N]);
  return (int)x6;
}

/* 7. A forward struct S declared in the operand of __builtin_constant_p is
   the file's, which an inner definition does not complete. */
int forward_tag(void) {
  (void)(__builtin_constant_p)(sizeof(struct S7 *));
  {
    typedef struct S7 *P;
    struct S7 { int m; };
    static unsigned long x7 = sizeof(char[1 + __builtin_types_compatible_p(P, struct S7 *)]);
    return (int)x7;
  }
}

int main(void) {
  int r[] = { dims(), len2(), typeof_literal(), attribute_arg(), own_name(),
              attributed_enum(), forward_tag() };
  int sum = 0;
  for (size_t i = 0; i < sizeof r / sizeof r[0]; i++) {
    printf("%d ", r[i]);
    sum += r[i];
  }
  printf("\n");
  return sum % 256;
}
