/* expect: lex.bad-ident-start at 4:5 count 1 */
/* A combining mark first in an identifier, in UTF-8: GCC 14 rejects it
   ("extended character is not valid at the start of an identifier", #626). */
int ́x = 1;
