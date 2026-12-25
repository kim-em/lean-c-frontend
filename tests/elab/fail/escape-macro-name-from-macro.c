/* expect: lex.bad-escape -std=c17 at 6:15 count 1 */
/* A function-like macro whose name comes from an object-like macro: at the
   closing ')' that the invocation reaches, as GCC 14 reports it (#634). */
#define ID(x) x
#define F ID
int c = F('\q');
int main(void) { return c; }
