/* expect: asm.memory-input */
int f(int x) { __asm__("" : : "m"(x + 1)); return x; }
