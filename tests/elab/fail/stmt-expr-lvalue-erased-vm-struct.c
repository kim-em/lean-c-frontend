/* expect: unsupported.stmt-expr-lvalue-erased-vm at 6:59 */
/* The same, of a structure, whose array member a value would give as a
   temporary's: refused, whatever the use (#447). */
struct T { int a[2]; };
struct T t;
int f(void) { int n = 0; return ({ (sizeof(int (*)[++n]), t); }).a[0]; }
