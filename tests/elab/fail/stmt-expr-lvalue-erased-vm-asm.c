/* expect: unsupported.stmt-expr-lvalue-erased-vm at 4:56 */
/* The same, as an `asm` memory input (#447). */
int x;
void f(void) { int n = 0; __asm__ volatile ("" :: "m" (({ (sizeof(int (*)[++n]), x); }))); }
