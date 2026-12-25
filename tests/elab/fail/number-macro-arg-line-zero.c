/* expect: lex.bad-number at 1:1 count 1 */
/* An invalid pp-number in a macro's argument after a #line 0: where it is
   written, on line 1, as every diagnostic is on a line from 1 (#642). */
#define ID(x) x
int a = ID(
#line 0
08);
