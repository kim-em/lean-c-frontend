/* expect: lex.bad-escape -std=c17 at 6:19 count 1 */
/* An unknown escape in a string literal in a function-like macro's
   argument, followed by a token of the macro's replacement: at the closing
   ')' of the invocation, where GCC 14 reports it (#634). */
#define FIRST(x) x[0]
int c = FIRST("\q");
int main(void) { return c; }
