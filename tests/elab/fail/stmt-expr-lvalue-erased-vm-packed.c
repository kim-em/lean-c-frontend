/* expect: unsupported.stmt-expr-lvalue-erased-vm at 7:26 */
/* The same, of an under-aligned member of a packed structure, which GCC
   assigns (#447): the value is not made an indirection, whose access
   would require the alignment of the member's type. */
struct __attribute__((packed)) S { char c; int x; };
struct S s;
int f(void) { int n = 0; ({ (sizeof(int (*)[++n]), s.x); }) = 2; return s.x + n; }
