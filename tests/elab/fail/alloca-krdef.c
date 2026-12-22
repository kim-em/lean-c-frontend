/* expect: unsupported.builtin */
/* A definition of alloca without a prototype returning void *: GCC compiles
   the calls as its builtin at -O0 and as calls of the definition at -O2
   (#365). */
typedef __SIZE_TYPE__ size_t;
static char b[64];
void *alloca(n) size_t n; { return n <= sizeof b ? b : 0; }
