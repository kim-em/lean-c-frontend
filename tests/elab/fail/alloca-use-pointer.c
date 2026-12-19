/* expect: unsupported.builtin at 5:43 */
/* A pointer to alloca: GCC calls an external alloca through it at -O0,
   which glibc does not define, and the builtin at -O2 (#365). */
typedef __SIZE_TYPE__ size_t; void *alloca(size_t);
void *f(size_t n) { void *(*fp)(size_t) = alloca; return fp(n); }
