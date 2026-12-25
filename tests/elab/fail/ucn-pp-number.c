/* expect: lex.bad-ucn at 4:11 count 1 */
/* A universal character name shall not designate a basic character (C11
   6.4.3p2), in a pp-number too, even in an unused macro, as GCC 14 (#626). */
#define X 1\u0041
int main(void) { return 0; }
