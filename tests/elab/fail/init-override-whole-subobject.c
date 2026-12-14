/* expect: unsupported.init-override */
struct p { int a, b; };
struct q { struct p x; };
void f(struct p v) { struct q w = { .x = v, .x.a = 1 }; (void)w; }
