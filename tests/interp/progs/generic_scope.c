/* Tags and enumerators declared in a generic selection's associations, in
   its controlling expression and in the operand of __builtin_constant_p
   are in scope from their declaration on (C17 6.2.1p4, p7), in source
   order: the controlling expression, then each association, its type name
   and then its expression, selected or not (#344). */
#include <stdio.h>
#include <stddef.h>

enum { N = 1 };

/* An enumerator declared in an association that is not selected shadows N
   for the rest of the block. */
int unselected(void) {
  (void)_Generic(0, int: 0, default: sizeof(enum { N = 2 }));
  int y = N;
  return y;
}

/* The selected expression comes before the type name that shadows N. */
int type_name_later(void) {
  int y = _Generic(0, int: N, enum { N = 2 }: 3);
  int z = N;
  return y * 10 + z;
}

/* A structure with members, declared in an association not selected. */
int struct_members(void) {
  (void)_Generic(0, int: 0, default: sizeof(struct S { int pad; int m; }));
  return (int)offsetof(struct S, m) * 100 + (int)sizeof(struct S);
}

int struct_members_more(void) {
  (void)_Generic(0, int: 0, default: sizeof(struct S2 { char pad[3]; int m; double d; }));
  struct S2 s = { "ab", 5, 2.0 };
  return (int)offsetof(struct S2, m) * 1000 + (int)offsetof(struct S2, d) * 10
         + (int)sizeof(struct S2) / 8 + s.m;
}

/* The operand of __builtin_constant_p. */
int constant_p(void) {
  int c = __builtin_constant_p(sizeof(enum { N = 3 }));
  int d = __builtin_constant_p(sizeof(struct W { int a[5]; }));
  return N * 1000 + c * 100 + d * 10 + (int)sizeof(struct W) / 4;
}

/* Nested generic selections. */
int nested(void) {
  int r = _Generic(0, long: sizeof(enum { P = 4 }),
                   int: _Generic(1L, int: sizeof(enum { Q = 5 }),
                                 default: P + 0 * sizeof(enum { P2 = 6 })),
                   default: 0);
  return r * 100 + Q * 10 + P2;
}

/* A declaration in the controlling expression. */
int controlling(void) {
  int r = _Generic(sizeof(enum { M = 7 }), size_t: M, default: 0);
  return r * 10 + M;
}

/* A tag declared in an association's type name, used in a later
   association's expression; one declared in an expression, used in a later
   type name. */
int type_name_tags(void) {
  int a = _Generic(0, struct U { int a; char b[12]; }: 1, default: (int)sizeof(struct U));
  int b = _Generic((struct V *)0, int: sizeof(struct V { int x, y, z; }),
                   struct V *: (int)sizeof(struct V), default: 9);
  return a * 100 + b;
}

/* default before the association that matches. */
int default_first(void) {
  return _Generic(0L, default: sizeof(enum { D = 3 }), int: D, long: D * 2);
}

/* The type name of a compound literal taken as the braced list of the
   object's initialiser (GNU). */
unsigned long cl = (__typeof__(sizeof(enum { CL = 2 }))){ 7 };

/* At file scope. */
int fs = _Generic(0, int: 1, default: sizeof(struct G { int a; long b; }));
struct G g = { 3, 4 };
const char *str = _Generic(0L, int: "no", default: "yes");
int fcp = __builtin_constant_p("abc") + __builtin_constant_p(sizeof(enum { FE = 9 }));

int main(void) {
  int r[] = { unselected(), type_name_later(), struct_members(), struct_members_more(),
              constant_p(), nested(), controlling(), type_name_tags(), default_first(),
              (int)cl + CL * 10, fs, (int)g.b, fcp * 10 + FE };
  int sum = 0;
  for (size_t i = 0; i < sizeof r / sizeof r[0]; i++) {
    printf("%d ", r[i]);
    sum += r[i];
  }
  printf("%s\n", str);
  return sum % 256;
}
