/* expect: lex.bad-escape -std=c17 at 4:5 count 1 */
/* A GNU escape in a character constant in #if, in an ISO dialect: an error,
   as in a literal outside #if and as GCC 14's -pedantic-errors (#626). */
#if '\x{41}' == 'A'
int x;
#endif
int main(void) { return 0; }
