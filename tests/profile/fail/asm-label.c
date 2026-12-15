/* expect: profile.asm-label at 3:12 */
/* An assembler name on an object declaration. */
extern int x __asm__("y");
int f(void) { return x; }
