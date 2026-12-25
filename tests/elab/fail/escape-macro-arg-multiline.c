/* expect: lex.bad-escape -std=c17 at 8:3 count 1 */
/* An invocation over several lines: at the line and column of the closing
   ')' of the outermost invocation, where GCC 14 reports it (#634), not at the
   macro name. */
#define ID(x) x
int c = ID(
  ID('\q')
  );
int main(void) { return c; }
