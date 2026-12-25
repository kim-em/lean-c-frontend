/* expect: lex.bad-escape -std=c17 at 5:25 count 1 */
/* GCC 14's delimited escapes are GNU extensions outside the GNU dialects
   (#600): an error there outside `__extension__`, as -pedantic-errors,
   where GCC 14 reports it, at the token after the string (#625). */
const char *s = "\x{41}";
