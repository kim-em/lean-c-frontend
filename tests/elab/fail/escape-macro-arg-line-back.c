/* expect: lex.bad-escape -std=c17 at 10:1 count 1 */
/* A #line that moves the presumed line back between the arguments of a
   chained call: the escape is at the last closing ')' read, where GCC 14
   reports it, whatever its presumed line (#634). (The second #line puts
   the ';' on a line of its own in the built-in preprocessor's text too.) */
#define ID(x) x
#define F(x) ID
#line 100
int a = F(0)('\q'
#line 10
)
#line 20
;
