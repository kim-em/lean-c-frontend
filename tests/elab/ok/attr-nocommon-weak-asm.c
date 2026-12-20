/* `nocommon` on a tentative definition made weak by another declaration
   of its symbol, through an assembler name (#419 review): a weak
   definition, as GCC makes it, with no `nocommon` recorded
   (`GlobalVar.nocommon` is only for an object that is not weak). */
int x __attribute__((nocommon));
extern int wx __asm__("x") __attribute__((weak));
int f(void) { return wx; }
