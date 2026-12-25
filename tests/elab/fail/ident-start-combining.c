/* expect: lex.bad-ident-start -std=c17 at 5:22 count 2 */
/* A combining mark first in an identifier (C11 6.4.2.1p3 and Annex D.2)
   is undefined behaviour; GCC 14 rejects it in every dialect ("universal
   character \u0301 is not valid at the start of an identifier", #626). */
int main(void) { int \u0301 = 7; return \u0301; }
