/* expect: lex.bad-ucn at 4:9 count 1 */
/* A universal character name outside C11 Annex D.1 continuing an identifier
   (6.4.2.1p3), even in an unused macro, as GCC 14 in every dialect (#628). */
#define M\u00a0 9
int main(void) { return 0; }
