/* expect: asm.operand-number */
int f(int x, int y) { __asm__("# %3, %0" : "+r"(x) : "r"(y) : "cc"); return x; }
