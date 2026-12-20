/* Size expressions in operands that are not evaluated (#386): GCC does
   not evaluate `++n` in any of them (whether it is evaluated is unspecified
   in a `sizeof` whose result it does not change, C17 6.7.6.2p5, and never
   in the others), and the AST drops each one, marking the `sizeof` or
   `_Alignof` node that had it (docs/AST.md, Variably modified types). A
   variable length `sizeof` evaluates its bounds and an operand that reads
   a named pointer, and does not read a stride whose bound is only in the
   arm its constant condition does not select (row). */
#include <stdio.h>
static int scalar(void) { int n = 0; (void)sizeof(((int (*)[++n])0) == 0); return 1 / (n + 1); }
static int pointer(void) { int n = 0; (void)sizeof(int (*)[++n]); return n; }
static int nested(void) { int n = 0; (void)sizeof(sizeof(int (*)[++n])); return n; }
static int alignof_type(void) { int n = 0; (void)_Alignof(int (*)[++n]); return n; }
static int alignof_expr(void) { int n = 0; (void)__alignof__(((int (*)[++n])0) == 0); return n; }
static int typeof_type(void) { int n = 0; (void)sizeof(typeof(int (*)[++n])); return n; }
static int typeof_expr(void) { int n = 1; typeof(((int (*)[++n])0) == 0) y = 0; return y + n; }
static int typeof_decl(void) { int n = 1; typeof(int (*)[++n]) y = 0; (void)y; return n; }
static int constant(void) { int n = 1; int a[sizeof(int (*)[++n])]; return (int)sizeof a + n; }
static int case_label(void) { int n = 1; switch (8) { case sizeof(int (*)[++n]): return 10 + n; } return n; }
static int kept(void) { int n = 0; int x = sizeof(int (*)[++n]) + 1; return n + x; }
static int vla_bound(void) { int n = 1; int a[sizeof(int (*)[++n]) + n]; return (int)sizeof a + n; }
static int vla_type(void) { int n = 0; (void)sizeof(int[2][++n]); return n; }
static int vla_arm(int n) { int (*p)[n] = 0; return (int)sizeof *(1 ? p : (int (*)[++n])0) + n; }
static int compat(void) { int n = 0; (void)__builtin_types_compatible_p(int (*)[++n], int *); return n; }
static int generic(void) { int n = 0; (void)_Generic(((int (*)[++n])0), default: 1); return n; }
static int row(void) { int n = 3; typedef int Row[n]; return (int)sizeof (0 ? (Row (*)[n])0 : 0)[0][0]; }
static int compound(void) { int n = 1; typedef int (*P)[n]; (void)sizeof(({ P p = (int (*)[++n]){0}; p; })); return n; }
static int prototype(void) { int n = 0; void (*fp)(int (*)[++n]) = 0; (void)fp; return n; }
int main(void) {
  printf("%d %d %d %d %d\n", scalar(), pointer(), nested(), alignof_type(), alignof_expr());
  printf("%d %d %d %d %d\n", typeof_type(), typeof_expr(), typeof_decl(), constant(), case_label());
  printf("%d %d %d %d\n", kept(), vla_bound(), vla_type(), vla_arm(3));
  printf("%d %d %d %d %d\n", compat(), generic(), prototype(), row(), compound());
  return 0;
}
