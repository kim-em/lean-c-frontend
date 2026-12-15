/* expect: unsupported.asm-constraint */
/* `N` is x86-64's unsigned 8-bit immediate; on AArch64 GCC's `N` is
   another constraint, which the frontend does not support. */
void f(void) { __asm__ volatile("// %0" : : "N"(5)); }
