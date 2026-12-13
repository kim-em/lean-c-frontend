/* expect: unsupported.atomic-object */
struct __attribute__((packed)) P { char c; int i; } s;
int f(void) { return __atomic_fetch_add(&s.i, 1, 5); }
