/* expect: unsupported.asm-immediate */
/* GCC rejects an address as an "i" operand on AArch64 ("impossible
   constraint"); its "S" constraint, which takes one, is outside the subset. */
int g;
void f(void) { __asm__ volatile("// %c0" : : "i"(&g)); }
