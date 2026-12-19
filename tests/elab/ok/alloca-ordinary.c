/* lean-cfront: -std=c17 */
/* In the ISO dialects alloca is an ordinary function, as in GCC (#365),
   which glibc does not define: the call is an ordinary call. */
typedef __SIZE_TYPE__ size_t;
void *alloca(size_t);
void *f(size_t n) { return alloca(n); }
void *g(size_t n) { return __builtin_alloca(n); }
