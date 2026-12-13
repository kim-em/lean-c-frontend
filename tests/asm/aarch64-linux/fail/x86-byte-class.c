/* expect: asm.constraint */
int f(int x) { __asm__("" : : "q"(x)); return x; }
