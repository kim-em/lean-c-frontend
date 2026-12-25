/* expect: lex.bad-number at 6:14 count 1 */
/* A pp-number pasted to a token of a macro's argument is reported where
   that token is written, as GCC 14 reports it (#642). */
#define P(x) x ## 8
#define ID(x) x
int a = ID(P(0));
