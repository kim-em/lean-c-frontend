/* expect: conv.incompatible */
/* An argument of no member's type, and not a null pointer constant. */
typedef union { int *p; long *q; } __attribute__((transparent_union)) U;
void f(U u);
void g(void) { f(1); }
