/* expect: unsupported.asm-alias-definition */
struct s1 { int a; };
struct s2 { int a; };
int st(struct s1 *) __asm__("st64");
int st64(struct s2 *p) { return p->a; }
