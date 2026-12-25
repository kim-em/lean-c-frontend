/* expect: lex.binary-constant -std=c17 at 6:3 count 1 */
/* A binary constant before C23, in a macro's argument, is reported where
   it is written, as GCC 14 reports it, not at the macro name (#642). */
#define ID(x) x
int a = ID(
  0b101);
