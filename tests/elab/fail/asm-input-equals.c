/* expect: asm.constraint */
int f(int x) { int y; __asm__("" : "=r"(y) : "=r"(x)); return y; }
