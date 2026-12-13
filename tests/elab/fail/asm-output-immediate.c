/* expect: asm.constraint */
int f(void) { int x; __asm__("" : "=i"(x)); return x; }
