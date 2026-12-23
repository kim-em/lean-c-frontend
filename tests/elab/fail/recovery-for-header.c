/* expect: parse.expected-expression at 5:28 count 4 */
/* An error in a for header is skipped to the header's ')': the rest of the
   header is not taken for statements, the body is parsed, and the header's
   declaration still declares its name (#583). GCC 14 gives the same four. */
int f(void) { for (int i = ; i < 2; i++) { int x = ; } return 0; }
typedef int T;
int g(void) { for (int T = ; T < 2; T++) T++; return 0; }
int h(void) { int i; for (i = 0; i < ; i++) {} return 0; }
