/* expect: lex.bad-escape at 4:20 count 1 */
/* An empty delimited escape is an error in every dialect, as in GCC 14,
   reported at the escape, not at the string (#600). */
const char *s = "ab\x{}";
