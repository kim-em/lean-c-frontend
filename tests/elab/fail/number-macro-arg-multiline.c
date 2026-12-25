/* expect: lex.bad-number at 8:5 count 1 */
/* An invalid pp-number in the argument of a chained call, on a later
   line than the macro name: where it is written, as GCC 14 reports it
   (#642). */
#define ID(x) x
#define F(x) ID
int a = F(0)(
    1e);
