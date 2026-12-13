/* expect: unsupported.atomic-order */
int x;
int g(void);
void f(void) { __atomic_fetch_add(&x, 1, g()); }
