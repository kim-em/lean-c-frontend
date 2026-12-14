/* expect: unsupported.asm-clobber-conflict */
/* An address with pointer arithmetic whose constraint allows a register
   the clobbers take: --emit=c prints it as `&*(h + 1)`, which GCC at -O0
   computes into a register ("impossible constraints"). */
int h[4];
void f(void) { __asm__ volatile("# %c0" : : "ai"(&h[1]) : "eax"); }
