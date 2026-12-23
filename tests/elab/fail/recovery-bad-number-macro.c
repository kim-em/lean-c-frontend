/* expect: lex.bad-number at 5:9 count 1 */
/* The error is at the macro's use, with its expansion chain, as a parse
   error there would be (#583). */
#define BAD 08
int n = BAD;
