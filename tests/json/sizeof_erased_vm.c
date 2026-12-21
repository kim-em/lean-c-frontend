/* The marker of a size expression that a `sizeof` or `_Alignof` drops
   (`erasedVM`, #386; docs/AST.md, Variably modified types), checked by
   tests/json/run.sh in the AST and the typed source tree: function NAME_m
   has exactly the marked nodes its name counts (m1, m2), NAME_u only
   unmarked ones, and NAME_v a variable length `sizeof` (`vlaSizeof`,
   never marked). */
struct S { int a[4]; int b; };

/* The issue's cases: a scalar and a pointer result. */
int scalar_m1(void) { int n = 0; (void)sizeof(((int (*)[++n])0) == 0); return 1 / (n + 1); }
int pointer_m1(void) { int n = 0; (void)sizeof(int (*)[++n]); return n; }
int pointer_expr_m1(void) { int n = 0; (void)sizeof((int (*)[++n])0); return n; }
/* Nested: the outer `sizeof` drops the inner one, which is marked too. */
int nested_m1(void) { int n = 0; (void)sizeof(sizeof(int (*)[++n])); return n; }
int nested_type_m1(void) { int n = 0; (void)sizeof(int[sizeof(int (*)[++n])]); return n; }
/* `_Alignof` and GNU `__alignof__`. */
int alignof_m1(void) { int n = 0; (void)_Alignof(int (*)[++n]); return n; }
int alignof_expr_m1(void) { int n = 0; (void)__alignof__(((int (*)[++n])0) == 0); return n; }
/* `typeof`: of a type name, of an expression that is not variably
   modified, and of one that is (evaluated, so marked when dropped). */
int typeof_m1(void) { int n = 0; (void)sizeof(typeof(int (*)[++n])); return n; }
int typeof_expr_m1(void) { int n = 0; (void)sizeof(typeof(((int (*)[++n])0) == 0)); return n; }
int typeof_vm_m1(int n, int (*p)[n]) { (void)sizeof(typeof(*p) *); return 0; }
/* Other constructs in the operand. */
int compat_m1(void) { int n = 0; return sizeof(__builtin_types_compatible_p(int (*)[++n], int *)); }
int generic_m1(void) { int n = 0; return sizeof(_Generic(((int (*)[++n])0), default: 1)); }
int proto_m1(void) { int n = 0; (void)sizeof(int (*)(int (*)[++n])); return n; }
int literal_m1(void) { int n = 0; (void)sizeof((int (*)[++n]){0}); return n; }
int constp_m1(void) { int n = 0; return sizeof(__builtin_constant_p((int (*)[++n])0)); }
int offsetof_m1(void) { int n = 0; return sizeof(__builtin_offsetof(struct S, a[sizeof(int (*)[++n]) - 6])); }
int compound_init_m1(void) { int n = 1; typedef int (*P)[n]; return sizeof(({ P p = (int (*)[++n]){0}; p; })); }
int stmt_expr_m1(void) { int n = 0; (void)sizeof(({ int (*q)[++n] = 0; q; })); return n; }
/* GNU `__alignof__` of a declared object, whose alignment is its type's
   or larger (an `alignofType` of the type with that alignment, #447), and
   of an indirection through a cast to a variably modified type that GCC
   gives the alignment of the pointer it converts (8). */
extern long plain_b, aligned16_b __attribute__((aligned(16)));
extern long *plain_p;
int alignof_decl_m1(void) { int n = 0; return __alignof__(_Generic((int (*)[++n])0, default: plain_b)); }
int alignof_decl_aligned_m1(void) { int n = 0; return __alignof__(_Generic((int (*)[++n])0, default: aligned16_b)); }
int alignof_vm_cast_m1(int n) { return __alignof__(*(char *)(long (*)[n])plain_p); }
/* A statement expression whose value is followed by a declaration that
   makes no statement (#447). */
int stmt_expr_trail_m1(void) { int n = 0; (void)sizeof(({ int (*q)[++n] = 0; q; typedef int T; })); return n; }
/* A statement expression that GCC folds to an lvalue past a marked size
   expression: a value, which keeps the marked node (#447), once, also
   when nested in another one. */
int stmt_expr_fold_m1(int x) { int n = 0; (void)({ (sizeof(int (*)[++n]), x); }); return 1 / (n + 1); }
int stmt_expr_fold_nested_m2(int x) { int n = 0; return ({ (sizeof(int (*)[++n]), ({ (_Alignof(int (*)[++n]), x); })); }) + n; }
/* A size expression without side effects is marked too. */
int pure_m1(int n) { (void)sizeof(int (*)[n]); return 0; }
/* In an expression the AST keeps. */
int kept_m2(void) { int n = 0; return (int)(sizeof(int (*)[++n]) + _Alignof(int (*)[++n])); }
/* Nothing written: `[*]`, a typedef name, a named object, `typeof` of
   one, and fixed sizes. */
int star_u(void) { return sizeof(int (*)(int [*])); }
int typedef_u(int n) { typedef int (*P)[n]; return sizeof(P); }
int object_u(int n) { int (*p)[n] = 0; return sizeof p + sizeof(typeof(p)); }
int fixed_u(void) { int n = 0; return sizeof(int (*)[2]) + sizeof(n) + _Alignof(int[3]); }
/* A variable length `sizeof`: its bounds are evaluated, and so is an
   operand that reads a named pointer, with the size expression in the arm
   its constant condition does not select. */
int vla_v(int n) { return sizeof(int[n][sizeof(int (*)[3])]); }
int vla_arm_v(int n) { int (*p)[n] = 0; return sizeof *(1 ? p : (int (*)[++n])0) + n; }
