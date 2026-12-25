/* expect: lex.bad-escape -std=c17 at 5:16 count 1 */
/* An unknown escape in a character constant in a function-like macro's
   argument: at the closing ')' of the invocation, where GCC 14 reports it (#634). */
#define ID(x) x
int c = ID('\q');
int main(void) { return c; }
