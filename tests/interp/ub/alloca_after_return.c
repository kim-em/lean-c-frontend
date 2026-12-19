/* expect-ub: dead-object */
/* The storage of __builtin_alloca ends when the function returns (#365). */
static char *make(void) { char *p = __builtin_alloca(4); p[0] = 'a'; return p; }
int main(void) { char *p = make(); return p[0] == 'a'; }
