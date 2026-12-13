/* expect: asm.matching */
int f(int x) { int y = 0; __asm__("" : "+r"(y) : "0"(x)); return y; }
