/* expect: expr.undeclared -std=c23 at 5:38 count 1 */
/* So are those of a `[[gnu::...]]` attribute on a statement, which GCC 14
   ignores with a warning ("'aligned' attribute ignored"), here on an
   expression statement (#548). */
int x; void g(void) { [[gnu::aligned(missing)]] x = 1; }
