/* expect: unsupported.asm-register */
struct s { long a; };
long f(void) { register struct s r __asm__("rax"); return r.a; }
