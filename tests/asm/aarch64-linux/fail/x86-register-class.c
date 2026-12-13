/* expect: asm.constraint */
int f(int x) { int y; __asm__("" : "=a"(y) : "r"(x)); return y; }
