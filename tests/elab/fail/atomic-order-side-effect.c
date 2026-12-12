/* expect: unsupported.atomic-order */
int x;
int g(void);
void f(void) { __atomic_store_n(&x, 1, g()); }
