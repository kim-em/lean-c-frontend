/* expect: conv.qualified-function-pointer */
/* gcc: initialization makes '__attribute__\(\(const\)\)' qualified function pointer from unqualified */
/* A pointer to a `const` function type made from one to the unqualified
   type: GCC's -Wdiscarded-qualifiers warning, for the `const` it reads as
   __attribute__((const)) (#384). Dropping it is silent. */
typedef int FT(int);
int f(int x) { return x + 1; }
const FT *p = f;
FT *q;
void g(void) { q = p; }
