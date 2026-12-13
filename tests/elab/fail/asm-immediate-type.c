/* expect: unsupported.asm-immediate */
void f(void) { __asm__("" : : "i"(1.5)); }
