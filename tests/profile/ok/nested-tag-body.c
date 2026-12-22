/* What --reject=nested-tag-body and --reject=array-self-init accept: tag
   bodies in declarations, members and parameters, sizeof and casts of types
   declared elsewhere, literal-only attribute arguments before a body, and
   attributes of the tag itself. */
struct S { int x; enum E { A, B } e; struct In { char c; } in; } s;
__attribute__((aligned(16))) struct T { int x; } t;
struct __attribute__((aligned(8))) U { int x; } u;
struct V { int x; } __attribute__((aligned(8))) v;
_Alignas(16) struct G { int x; } g;
enum { N = sizeof(struct S) };
int f(void *p) {
  struct L { int y; } l = { (int)sizeof(struct L) };
  int a[sizeof(struct S)];
  a[0] = ((struct S *)p)->x + l.y;
  return a[0] + (int)sizeof(struct T) + _Alignof(struct U) + N + B;
}
/* Named tags in _Generic association type names (c-testsuite 00219). */
int gen(struct T x) { return _Generic(x, struct T: 1, struct U: 2, default: 0); }
/* Compound literals outside nested positions, as in musl's asuint. */
unsigned bits(float x) { return ((union { float f; unsigned i; }){x}).i; }
int fixed(void) { int a[2] = { (struct { int x; }){1}.x, 2 }; return a[0]; }
/* Positions the elaborator handles in source order since #344 and #353:
   _Generic (associations, type names and the controlling expression),
   __builtin_constant_p (also with a forward reference to a tag, lvcc's
   v4), sizeof, _Alignof, casts, typeof and compound literals, with a tag
   body in their operands. */
#include <stddef.h>
enum { N1 = 1 };
int generic_default(void) { (void)_Generic(0, int: 0, default: sizeof(enum { N1 = 2 })); return N1; }
int generic_type(void) { return _Generic(0, int: N1, enum { N1 = 2 }: 3); }
int generic_offsetof(void) {
  (void)_Generic(0, int: 0, default: sizeof(struct G { int pad; int m; }));
  return offsetof(struct G, m);
}
int constant_p(void) { (void)__builtin_constant_p(sizeof(enum { N1 = 3 })); return N1; }
int constant_p_forward(void) {
  (void)(__builtin_constant_p)(sizeof(struct F *));
  {
    typedef struct F *P;
    struct F { int m; };
    static unsigned long x = sizeof(char[1 + __builtin_types_compatible_p(P, struct F *)]);
    return x;
  }
}
int typeof_literal(void) { int x = (__typeof__((enum { N1 = 2 }){0})){3}; return x + N1; }
int typeof_sizeof(void) { int x = (__typeof__((int)sizeof(enum { N1 = 2 }))){3}; return x + N1; }
int cast_body(void) { return (int)(enum { N1 = 2 })N1; }
int one_bound(void) { return sizeof(char[sizeof(enum { N1 = 2 })]) + sizeof(char[N1]); }
/* References to visible tags, and an _Alignas, which does not reorder the
   declaration. */
struct VT { int x; };
int visible_tags(void) {
  return _Generic(0, int: 1, default: sizeof(struct VT)) + __builtin_constant_p(sizeof(struct VT));
}
_Alignas(int) struct AL { int x; } al;
/* Positions the elaborator handles in source order since #347 (each checked
   against GCC 14): a body in one of several adjacent array dimensions, in
   an aligned attribute's argument or after one that names something, and
   in the initialiser of an array of unknown size with a designator
   (through a typedef and in a compound literal); and an array of unknown
   size whose designators name it (through parentheses, a typedef and an
   array of function pointers), which array-self-init no longer rejects. */
enum { N2 = 1 };
int bound_first(void) { return sizeof(char[sizeof(enum { N2 = 2 })][N2]); }
enum { N3 = 1 };
int bound_second(void) { char a[N3][sizeof(enum { N3 = 3 })]; return sizeof a * 10 + N3; }
enum { N4 = 1 };
int bound_attributed(void) {
  static unsigned long x = sizeof(char[sizeof(enum __attribute__((packed, unused)) { N4 = 2 })][N4]);
  return x;
}
enum { N5 = 32 };
int aligned_argument(void) { __attribute__((aligned(N5))) enum { N5 = 2 } v; return __alignof__(v) * 10 + N5; }
enum { N6 = 8 };
int attribute_before(void) {
  typedef __attribute__((aligned(N6))) enum { N6 = 16 } T6;
  struct { char c; T6 t; } s;
  return offsetof(__typeof__(s), t);
}
enum { N7 = 1 };
int init_length(void) { static int a[] = { sizeof(enum { N7 = 2 }), [N7] = 9 }; return sizeof a / sizeof a[0]; }
enum { N8 = 3 };
typedef int A8[];
int typedef_init(void) { A8 a = { (enum { N8 = 2 }){0}, [N8] = 9 }; return sizeof a / sizeof a[0]; }
enum { N9 = 1 };
int literal_init(void) { int *p = (int[]){ (enum { N9 = 2 }){0}, 0, 0, [N9] = 9 }; return p[1] * 10 + p[2]; }
int a10[4];
int self_init(void) { static char a10[] = { [sizeof a10[0]] = 1 }; return sizeof a10; }
int a11[4];
int self_init_paren(void) { static char (a11)[] = { [sizeof a11[0]] = 1 }; return sizeof a11; }
int a12[4];
typedef char A12[];
int self_init_typedef(void) { static A12 a12 = { [sizeof a12[0]] = 1 }; return sizeof a12; }
struct { char c[16]; } fp13[4];
void g13(void);
int self_init_function_pointers(void) {
  static void (*fp13[])(void) = { [sizeof fp13[0] - 1] = g13 };
  return sizeof fp13 / sizeof fp13[0];
}
