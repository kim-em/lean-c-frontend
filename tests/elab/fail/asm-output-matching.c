/* expect: asm.constraint */
int f(int x) { int y; __asm__("" : "=0"(y) : "r"(x)); return y; }
