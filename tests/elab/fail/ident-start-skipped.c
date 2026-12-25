/* expect: lex.bad-ident-start at 5:1 count 1 */
/* A combining mark first in an identifier, in UTF-8, in a skipped group:
   GCC 14 rejects it there too (#628). */
#if 0
́x
#endif
int main(void) { return 0; }
