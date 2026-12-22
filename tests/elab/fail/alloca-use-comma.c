/* expect: unsupported.builtin at 4:32 */
/* GCC folds (0, alloca) to alloca and compiles the call as its builtin (#365). */
typedef __SIZE_TYPE__ size_t; void *alloca(size_t);
void *f(size_t n) { return (0, alloca)(n); }
