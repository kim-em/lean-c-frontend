/* expect-ub: dead-object */
/* A pointer to a dead object passed for a transparent union parameter that
   the callee ignores. */
typedef union { int *ip; const void *vp; } __attribute__((transparent_union)) U;
static int ignore(U u) { (void)u; return 0; }
static int *dangle(void) { int x = 3; return &x; }
int main(void) { return ignore(dangle()); }
