/* expect: unsupported.asm-atomic */
_Atomic int a;
void f(void) { __asm__("" : "=m"(a)); }
