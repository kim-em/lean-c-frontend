/* expect: asm.template */
/* AArch64 has no punctuation operands: GCC rejects x86-64's %; ("invalid
   %-code"). */
void f(void) { __asm__ volatile("nop %;" : : ); }
