/* lean-cfront: -std=c17 */
/* Old-style definitions of GCC's built-in functions, their first
   declarations, whose parameters agree with the built-in's: GCC 14 forgets
   them all the same, so that a later prototype need not agree with them
   (#389). The calls are through the prototype's composite. */
int abs(x) int x; { return x < 0 ? -x : x; }
int abs(long);
void exit(status) int status; { for (;;) (void)status; }
void exit(void);
int f(void) { return abs(2L); }
