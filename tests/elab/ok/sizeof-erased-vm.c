/* A size expression of a variably modified type name in an operand that is
   not evaluated (#386): the scalar and pointer results of the issue,
   nested, `_Alignof`, `__alignof__` and `typeof` variants. Whether `++n` is
   evaluated is unspecified (C17 6.7.6.2p5); it is not, as in GCC, and each
   `sizeofType` or `alignofType` node that drops one is marked (`erasedVM`;
   tests/json/sizeof_erased_vm.c checks the markers). */
int scalar(void) { int n = 0; (void)sizeof(((int (*)[++n])0) == 0); return 1 / (n + 1); }
int pointer(void) { int n = 0; (void)sizeof(int (*)[++n]); return n; }
int nested(void) { int n = 0; (void)sizeof(sizeof(int (*)[++n])); return n; }
int nested_type(void) { int n = 0; (void)sizeof(int[sizeof(int (*)[++n])]); return n; }
int alignof_type(void) { int n = 0; (void)_Alignof(int (*)[++n]); return n; }
int alignof_expr(void) { int n = 0; (void)__alignof__(((int (*)[++n])0) == 0); return n; }
int typeof_type(void) { int n = 0; (void)sizeof(typeof(int (*)[++n])); return n; }
int typeof_expr(void) { int n = 0; (void)sizeof(typeof(((int (*)[++n])0) == 0)); return n; }
int typeof_vm(int n, int (*p)[n]) { (void)sizeof(typeof(*p) *); return 0; }
