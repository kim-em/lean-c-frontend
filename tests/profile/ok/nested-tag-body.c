/* What --reject=nested-tag-body accepts: tag bodies in declarations,
   members and parameters, sizeof and casts of types declared elsewhere,
   literal-only attribute arguments before a body, and attributes of the
   tag itself. */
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
