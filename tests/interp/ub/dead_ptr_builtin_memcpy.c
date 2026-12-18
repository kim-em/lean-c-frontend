/* expect-ub: dead-object */
/* __builtin_memcpy with a pointer to a dead object and a count of zero. */
static const void *dangle(void) { int x = 3; return &x; }
int main(void) { int dst; __builtin_memcpy(&dst, dangle(), 0); return 0; }
