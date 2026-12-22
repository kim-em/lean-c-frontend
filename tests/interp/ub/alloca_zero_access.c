/* expect-ub: out-of-bounds */
/* alloca(0) gives a non-null pointer to no bytes (#365). */
int main(void) { volatile unsigned long n = 0; char *p = __builtin_alloca(n); p[0] = 1; return 0; }
