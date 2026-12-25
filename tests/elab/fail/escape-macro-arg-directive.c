/* expect: lex.bad-escape -std=c17 at 11:1 count 1 */
/* An #if between the arguments of an invocation expands its own macros,
   which do not replace the invocation being read: the escape is still at
   the closing ')' of the chained call, where GCC 14 reports it (#634). */
#define ON 1
#define ID(x) x
#define F(x) ID
int a = F(0)('\q'
#if ON
#endif
);
