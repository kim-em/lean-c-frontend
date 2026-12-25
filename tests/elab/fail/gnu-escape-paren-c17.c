/* expect: lex.bad-escape -std=c17 at 5:21 count 1 */
/* GCC 14's GNU escapes `\(`, `\[`, `\{` and `\%` are the characters
   themselves; outside the GNU dialects they need `__extension__` (#591).
   At the token after the string, as GCC 14 (#625). */
const char *s = "\(";
