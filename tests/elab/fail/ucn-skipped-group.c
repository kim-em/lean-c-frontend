/* expect: lex.bad-ucn -std=c17 at 6:1 count 1 */
/* A universal character name of a basic character (6.4.3p2) on a line of a
   skipped group: universal character names are formed in translation phase
   3, before conditional inclusion, so GCC 14 rejects it there too (#628). */
#if 0
M\u0041
#endif
int main(void) { return 0; }
