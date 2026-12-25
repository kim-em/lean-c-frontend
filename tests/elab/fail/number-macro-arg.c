/* expect: lex.bad-number at 5:14 count 1 */
/* An invalid pp-number in a macro's argument is reported where it is
   written, as GCC 14 reports it, not at the macro name (#642). */
#define ID(x) x
int a = ID(  08);
