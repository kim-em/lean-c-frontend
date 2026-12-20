/* expect: decl.builtin-mismatch */
/* gcc: argument 'p' doesn't match built-in prototype */
/* A pointer to a structure is not memset's void * (#389 review). */
struct S;
void *memset(p, c, n) struct S *p; int c; unsigned long n; { return 0; }
