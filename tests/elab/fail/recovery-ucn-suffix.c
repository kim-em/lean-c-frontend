/* expect: lex.bad-suffix at 5:9 count 1 */
/* A universal character name continues a pp-number (C11 6.4.8), so
   `1\u00e9` is one constant with an invalid suffix, one error, as in
   GCC 14 (#591). */
int a = 1\u00e9;
