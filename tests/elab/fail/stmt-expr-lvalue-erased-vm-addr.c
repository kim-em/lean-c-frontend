/* expect: unsupported.stmt-expr-lvalue-erased-vm at 7:44 */
/* The same, its address taken, of an under-aligned member of a packed
   structure: an atomic builtin must see the member, whose access GCC
   makes unaligned (#447). */
struct __attribute__((packed)) S { char c; int x; };
struct S s;
int f(void) { int n = 0; __atomic_store_n(&({ (sizeof(int (*)[++n]), s.x); }), 2, __ATOMIC_SEQ_CST); return s.x; }
