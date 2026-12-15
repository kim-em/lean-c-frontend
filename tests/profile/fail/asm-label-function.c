/* expect: profile.asm-label at 3:5 */
/* An assembler name on a function declaration, before its definition. */
int f(void) __asm__("g");
int f(void) { return 0; }
