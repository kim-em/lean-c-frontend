/* expect-ub: indeterminate-read */
/* The contents of new alloca storage are indeterminate (#365). */
int main(void) { int *p = __builtin_alloca(sizeof *p); return *p; }
