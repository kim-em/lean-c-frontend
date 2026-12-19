/* A function alloca with internal linkage is an ordinary function in the
   GNU dialects too, as in GCC (#365). */
typedef __SIZE_TYPE__ size_t;
static char pool[64];
static void *alloca(size_t n) { return n <= sizeof pool ? pool : 0; }
void *f(size_t n) { return alloca(n); }
