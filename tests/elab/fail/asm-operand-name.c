/* expect: asm.operand-name */
int f(int x) { __asm__("mov %[src], %0" : "=r"(x)); return x; }
