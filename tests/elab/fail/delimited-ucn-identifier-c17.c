/* expect: lex.stray-character -std=c17 at 4:6 */
/* In the ISO dialects GCC 14 reads no delimited universal character name
   in an identifier: `\` is a stray character (#600). */
int a\u{e9};
