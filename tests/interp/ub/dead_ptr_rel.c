/* expect-ub: dead-object */
/* Relational comparison of pointers to the same dead array. */
char *f(void) { char a[4] = "abc"; return a; }
char *g(char *p) { return p; }
int main(void) { char a[2]; return g(a) < f(); }
