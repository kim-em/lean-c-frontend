/* expect: lex.stray-character at 5:16 count 1 */
/* A stray character in a macro's argument is reported where it is
   written, as GCC 14 reports it, not at the macro name (#642). */
#define ID(x) x
int a = ID(1   @);
