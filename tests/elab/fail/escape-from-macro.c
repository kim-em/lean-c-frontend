/* expect: lex.bad-escape at 5:26 count 1 */
/* An unknown escape in a string literal from a macro: at the token after
   the literal, where GCC 14 reports it, not inside the macro (#625). */
#define S "ab\q"
int main(void) { return S[0]; }
