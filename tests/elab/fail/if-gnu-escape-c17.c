/* expect: lex.bad-escape -std=c17 at 4:13 count 1 */
/* `\e` in a character constant in #if, in an ISO dialect, also in an
   operand that is not evaluated, as GCC 14's -pedantic-errors (#626). */
#if 1 ? 1 : '\e'
int x;
#endif
int main(void) { return 0; }
