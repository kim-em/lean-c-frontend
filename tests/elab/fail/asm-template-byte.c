/* expect: unsupported.asm-string */
void f(void) { __asm__(".byte 0\xff"); }
