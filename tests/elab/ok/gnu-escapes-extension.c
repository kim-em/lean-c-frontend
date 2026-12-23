/* lean-cfront: -std=c17 */
/* GCC 14's GNU escapes `\(`, `\[`, `\{`, `\%`, `\e` and `\E` are accepted
   under `__extension__` in the ISO dialects, as `-pedantic-errors` accepts
   them there (#591). */
const char s[] = __extension__ "\(\[\{\%";
char e = __extension__ '\E';
