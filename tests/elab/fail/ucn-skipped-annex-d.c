/* expect: lex.bad-ucn at 9:3 count 1 */
/* A universal character name outside C11 Annex D.1 in an identifier of a
   nested skipped group, as GCC 14 (#628); the string literal and character
   constant on the line before are not read (GCC 14 does not read them
   either). */
#if 0
"\u0041" '\u0041'
#if 1
x M\u00a0
#endif
#endif
int main(void) { return 0; }
