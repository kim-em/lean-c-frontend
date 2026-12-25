/* expect: lex.bad-escape -std=c17 at 12:9 count 1 */
/* A #line in an invocation's arguments that moves the line back: the
   tokens after the invocation are on the lines it gives them, also in the
   built-in preprocessor's text (#642). */
#define ID(x) x
#line 100
int a = ID(1
#line 10
);
int b;
int c = '\q';
