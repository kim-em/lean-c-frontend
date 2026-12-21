/* Objects made in size expressions that are not evaluated (#509): a
   compound literal, a statement expression's object or a hidden bound in
   the bound of a type name whose size expressions are not evaluated (a
   `sizeof` or `_Alignof` of a type that is not a variable length array, a
   cast in a static initialiser, `_Alignas` of a type name, a parameter's
   declarator in a prototype that is not a definition's). GCC evaluates
   none of them (the probes `g` and `p = &(int){n}` are not run), and the
   AST lists each object, never initialised, all the same, as it lists
   those of a `sizeof` operand (`sizeof ((int){n})`) and of
   `__builtin_types_compatible_p` (docs/AST.md, What typing makes), which
   `--emit=locals-check` checks (tests/elab/run.sh); so are the objects a
   statement expression that is itself dropped declares (dropped_scope).
   Such an object of variably modified type is in the function's list only,
   so a `case` label or a `goto` past it does not jump into the scope of a
   variably modified identifier, in the AST or in the --emit=c output (sw_*,
   goto_operand). A variable length array type name's bound is evaluated,
   its literal made (vla). */
#include <stdio.h>
static int cnt;
static int g(int n) { cnt++; return n; }
static int issue(int n) { return sizeof(int (*)[(int){n}]); }
static int probe(int n) { cnt = 0; int r = sizeof(int (*)[(int){g(n)}]); return r + cnt; }
static int address(int n) { int *p = 0; (void)sizeof(int (*)[*(p = &(int){n})]); return p != 0; }
static int align_type(int n) { cnt = 0; int r = _Alignof(int (*)[(int){g(n)}]); return r + cnt; }
static int gnu_align(int n) { cnt = 0; int r = __alignof__(int (*)[(int){g(n)}]); return r + cnt; }
static int two(int n) { cnt = 0; int r = sizeof(int (*)[(int){g(n)}][(int){g(n)}]); return r + cnt; }
static int sum(int n) { return sizeof(int (*)[(int){n} + (int){n}]); }
static int arm(int n) { return sizeof(int (*)[n ? (int){n} : 1]); }
static int array(int n) { return sizeof(int (*)[((int []){n, 2})[1]]); }
static int member(int n) { struct s { int a; }; return sizeof(int (*)[((struct s){n}).a]); }
static int stmt_expr(int n) { cnt = 0; int r = sizeof(int (*)[({ int x = g(n); x; })]); return r + cnt; }
static int hidden(int n) { cnt = 0; int r = sizeof(int (*)[sizeof(int[g(n)])]); return r + cnt; }
static int hidden_literal(int n) { return sizeof(int (*)[sizeof(int[n][(int){n}])]); }
static int stmt_expr_vla(int n) { return sizeof(int (*)[({ int a[n]; (int)sizeof a; })]); }
static int nested_pointer(int n) { return sizeof(int (*(*)[(int){n}])[(int){n}]); }
static int inner_block(int n) { { return sizeof(int (*)[(int){n}]); } }
static int in_stmt_expr(int n) { return ({ sizeof(int (*)[(int){n}]); }); }
static int for_decl(int n) { for (int i = sizeof(int (*)[(int){n}]); i; ) return i; return 0; }
static int nested_sizeof(int n) { return sizeof(sizeof(int (*)[(int){n}])); }
static int constant(int n) { int a[sizeof(int (*)[(int){n}])]; return sizeof a; }
static int generic(int n) { return _Generic(sizeof(int (*)[(int){n}]), unsigned long: 1, default: 2); }
static int compat(int n) { return __builtin_types_compatible_p(typeof(sizeof(int (*)[(int){n}])), unsigned long); }
static int typeof_sizeof(int n) { typeof(sizeof(int (*)[(int){n}])) x = 1; return x; }
static int both(int n) { return (int)sizeof(int (*)[(int){n}]) + (int)_Alignof(int (*)[(int){n}]); }
static int case_body(int n) { int r = 0; switch (n) { case 3: r = sizeof(int (*)[(int){n}]); } return r; }
static int static_cast(int n) { cnt = 0; static int (*p)[1] = (int (*)[(int){g(n)}])0; return (p == 0) + cnt; }
static int alignas_type(int n) { cnt = 0; _Alignas(int (*)[(int){g(n)}]) int x = 1; return x + cnt; }
static int alignas_vla(int n) { cnt = 0; _Alignas(int [(int){g(n)}]) int x = 1; return x + cnt; }
static int proto_ptr(int n) { cnt = 0; int (*fp)(int (*)[(int){g(n)}]) = 0; return (fp == 0) + cnt; }
static int proto_param(int n) { int (*fp)(int m, int (*)[(int){m}]) = 0; return fp == 0; }
static int proto_addr(int n) { int *p = 0; int (*fp)(int (*)[*(p = &(int){n})]) = 0; return (fp == 0) + (p != 0); }
static int block_decl(int n) { cnt = 0; void h(int a[(int){g(n)}]); return 1 + cnt; }
static int proto_typedef(int n) { cnt = 0; typedef void T(int (*)[(int){g(n)}]); return 1 + cnt; }
static int proto_sizeof(int n) { cnt = 0; int r = sizeof(void (*)(int, int[(int){g(n)}])); return r + cnt; }
static int proto_both(int n) { return sizeof(int (*(*)(int (*)[(int){n}]))[(int){n}]); }
static int proto_member(int n) { struct s { void (*fp)(int (*)[(int){n}]); }; return sizeof(struct s); }
static int proto_compat(int n) { return __builtin_types_compatible_p(void (*)(int (*)[(int){n}]), int); }
static int proto_generic(int n) { return _Generic(0, void (*)(int (*)[(int){n}]): 1, default: 2); }
static int vm_literal(int n) { return sizeof(int (*)[!!(int (*)[n]){0} + 1]); }
static int vm_literal_alignas(int n) { _Alignas(int (*)[!!(int (*)[n]){0} + 1]) int x = 1; return x; }
static int vm_literal_proto(int n) { int (*fp)(int a[!!(int (*)[n]){0} + 1]) = 0; return fp == 0; }
static int dropped_scope(int n) { return sizeof(({ sizeof((int){n}); })); }
static int dropped_scope_bound(int n) { return sizeof(int (*)[({ sizeof(int (*)[(int){n}]); })]); }
static int dropped_scope_generic(int n) { return _Generic(({ sizeof((int){n}); }), default: 1); }
static int dropped_scopes(int n) { return sizeof(({ int y = sizeof((int){n}); ({ int z = sizeof((int){y}); z; }); })); }
static int sw_sizeof(int n) { switch (n) { case 3: return sizeof(int (*)[!!(int (*)[n]){0} + 1]); } return 0; }
static int sw_alignof(int n) { switch (n) { case 3: return _Alignof(int (*)[!!(int (*)[n]){0} + 1]); } return 0; }
static int sw_alignas(int n) { switch (n) { case 3: { _Alignas(int (*)[!!(int (*)[n]){0} + 1]) int x = 1; return x; } } return 0; }
static int sw_proto(int n) { switch (n) { case 3: { int (*p)(int a[!!(int (*)[n]){0} + 1]) = 0; return p == 0; } } return 0; }
static int sw_static(int n) { switch (n) { case 3: { static int (*p)[1] = (int (*)[!!(int (*)[n]){0} + 1])0; return p == 0; } } return 0; }
static int sw_operand(int n) { switch (n) { case 3: return sizeof((int (*)[n]){0}); } return 0; }
static int sw_generic(int n) { switch (n) { case 3: return _Generic((int (*)[n]){0}, default: 1); } return 0; }
static int goto_operand(int n) { if (n) goto out; { return sizeof((int (*)[n]){0}); } out: return 2; }
static int vla(int n) { cnt = 0; int r = sizeof(int [(int){g(n)}]); return r + cnt; }
int main(void) {
  printf("%d %d %d %d %d %d\n", issue(3), probe(3), address(3), align_type(3), gnu_align(3), two(3));
  printf("%d %d %d %d %d %d\n", sum(3), arm(3), array(3), member(3), stmt_expr(3), hidden(3));
  printf("%d %d %d %d %d %d\n", hidden_literal(3), stmt_expr_vla(3), nested_pointer(3), inner_block(3), in_stmt_expr(3), for_decl(3));
  printf("%d %d %d %d %d %d\n", nested_sizeof(3), constant(3), generic(3), compat(3), typeof_sizeof(3), both(3));
  printf("%d %d %d %d %d %d\n", case_body(3), static_cast(3), alignas_type(3), alignas_vla(3), proto_ptr(3), proto_param(3));
  printf("%d %d %d %d %d %d\n", proto_addr(3), block_decl(3), proto_typedef(3), proto_sizeof(3), proto_both(3), proto_member(3));
  printf("%d %d %d %d %d %d\n", proto_compat(3), proto_generic(3), vm_literal(3), vm_literal_alignas(3), vm_literal_proto(3), dropped_scope(3));
  printf("%d %d %d %d %d %d\n", dropped_scope_bound(3), dropped_scope_generic(3), dropped_scopes(3), sw_sizeof(3), sw_alignof(3), sw_alignas(3));
  printf("%d %d %d %d %d %d\n", sw_proto(3), sw_static(3), sw_operand(3), sw_generic(3), goto_operand(3), vla(3));
  return 0;
}
