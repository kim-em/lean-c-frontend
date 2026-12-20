/* expect: conv.qualified-function-pointer */
/* gcc: return makes '__attribute__\(\(const\)\)' qualified function pointer from unqualified */
/* A return through `__typeof__` of a function (#384): the result of `?:`
   of a `const` and an unqualified function pointer has the qualifiers
   both have, none, and returning it as a pointer to the `const` type
   warns. */
int f(int x) { return x + 1; }
const __typeof__(f) *pc = (const __typeof__(f) *)f;
const __typeof__(f) *r(int c) { return c ? pc : f; }
