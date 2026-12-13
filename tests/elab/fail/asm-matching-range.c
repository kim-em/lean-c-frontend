/* expect: asm.matching */
int f(int x) { int y; __asm__("" : "=r"(y) : "1"(x)); return y; }
