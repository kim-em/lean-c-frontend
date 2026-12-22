/* Functions declared with qualified function types and defined without
   them (#384, lvcc's case `extern const FT f; int f(int x) { ... }`): GCC
   merges the qualifiers of every declaration, in either order (`a`, `b`),
   `const` with `volatile` (`c`), with internal linkage too (`s`), and a
   pointer to the unqualified type takes the decay silently. The frontend
   records them (`FunctionDecl.typeQuals`). `c` is `volatile`, which GCC
   reads as noreturn, and is never called. */
#include <stdio.h>
typedef int FT(int);
extern const FT f;
int f(int x) { return x; }
int a(int);
const FT a;
const FT b;
int b(int x) { return x + 2; }
const FT c;
volatile FT c;
static const FT s;
static int s(int x) { return x * 3; }
int a(int x) { return x + 1; }
int c(int x) { (void)x; for (;;) ; }
#define T(e, t) __builtin_types_compatible_p(__typeof__(e), t)
int main(void) {
  int (*p)(int) = f;
  const FT *pa = a;
  FT *pb = b;
  const volatile FT *pc = c;
  printf("%d %d %d %d %d\n", T(&f, const FT *), T(&a, const FT *), T(&b, const FT *),
         T(&c, const volatile FT *), T(&s, const FT *));
  printf("%d %d %d %d\n", p(4), pa(1), pb(1), s(2));
  (void)pc;
  return p(0);
}
