/* expect: lex.bad-escape at 5:5 count 1 */
/* An escape diagnostic about a character constant in #if from a macro is at
   the macro name, where GCC 14 reports it (#628). */
#define C 'ab\x{}'
#if C
#endif
int main(void) { return 0; }
