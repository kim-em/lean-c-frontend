/* expect: asm.operand-number */
int f(int x) { __asm__("mov %1, %0" : "=r"(x)); return x; }
