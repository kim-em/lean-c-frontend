/* expect: unsupported.asm-matching */
int f(int x) { int y; __asm__("" : "=m"(y) : "0"(x)); return y; }
