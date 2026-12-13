/* expect: asm.matching */
int f(int x, int y) { int o; __asm__("" : "=r"(o) : "0"(x), "0"(y)); return o; }
