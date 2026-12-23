/* expect: lex.bad-escape -std=c17 at 4:17 count 1 */
/* GCC 14's GNU escapes `\(`, `\[`, `\{` and `\%` are the characters
   themselves; outside the GNU dialects they need `__extension__` (#591). */
const char *s = "\(";
