/* expect: conv.qualified-function-pointer */
/* gcc: passing argument 1 of 'call' makes '__attribute__\(\(noreturn\)\)' qualified function pointer from unqualified */
/* An argument: a pointer to a `volatile` function type, which GCC reads as
   __attribute__((noreturn)), made from one to the `const` type (#384). */
typedef void FT(int);
void call(volatile FT *q);
void g(const FT *p) { call(p); }
