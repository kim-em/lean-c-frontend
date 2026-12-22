/* expect: unsupported.common-symbol at 5:5 */
/* A common symbol made weak by another declaration of its symbol, through
   an assembler name (#419 review): GCC's assembler rejects it (with
   -fcommon, so does a tentative definition without the attribute). */
int x __attribute__((common));
extern int wx __asm__("x") __attribute__((weak));
int f(void) { return wx; }
