/* expect: lex.bad-escape at 5:25 count 1 */
/* An empty delimited escape is an error in every dialect, as in GCC 14,
   reported where GCC 14 reports it, at the token after the string
   (#625). */
const char *s = "ab\x{}";
