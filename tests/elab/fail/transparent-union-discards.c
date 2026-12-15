/* expect: conv.discards-qualifiers gcc=-Werror=discarded-qualifiers */
/* No member takes a const int * without dropping its qualifier. */
typedef union { int *p; long *q; } __attribute__((transparent_union)) U;
void f(U u);
void g(const int *c) { f(c); }
