/* expect-ub: out-of-bounds */
/* The object has the size asked for (#365). */
int main(void) { char *p = __builtin_alloca(4); p[4] = 1; return 0; }
