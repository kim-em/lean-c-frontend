/* expect: lex.stray-character at 4:6 count 1 */
/* A UTF-8 character outside C11 Annex D.1 is no identifier character: a
   stray character after the identifier M, as in GCC 14 (#628). */
int M  = 1;
