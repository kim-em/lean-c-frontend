/* expect: lex.bad-escape -std=c17 at 4:17 count 1 */
/* GCC 14's delimited escapes are GNU extensions outside the GNU dialects
   (#600): an error there outside `__extension__`, as -pedantic-errors. */
const char *s = "\x{41}";
