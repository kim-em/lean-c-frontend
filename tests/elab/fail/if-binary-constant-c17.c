/* expect: lex.binary-constant -std=c17 at 4:5 count 1 */
/* A binary constant in #if before C23, in an ISO dialect: an error, as
   outside #if and as GCC 14's -pedantic-errors (#603). */
#if 0b1
int x;
#endif
int main(void) { return 0; }
