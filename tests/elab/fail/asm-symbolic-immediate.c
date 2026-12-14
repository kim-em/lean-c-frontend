/* expect: unsupported.asm-immediate */
_Thread_local int tl;
void f(void) { __asm__ volatile("# %0" : : "i"(&tl)); }
