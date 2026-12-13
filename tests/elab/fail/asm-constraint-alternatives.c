/* expect: unsupported.asm-constraint */
int f(int x) { int y; __asm__("" : "=r,m"(y) : "r,r"(x)); return y; }
