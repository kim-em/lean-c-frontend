/* expect: asm.operand-name */
int f(int x) { int y; __asm__("" : [a] "=r"(y) : [a] "r"(x)); return y; }
