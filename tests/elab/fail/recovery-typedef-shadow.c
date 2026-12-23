/* expect: parse.expected-expression at 6:33 count 2 */
/* A declarator that was read declares its name even if its declaration
   then fails, as in GCC: `T` is an object below, so `T = 1;` and `T[0]++;`
   are expressions (#583). GCC 14 gives the same two. */
typedef int T;
void f(void) { { int T = 1, U = ; T = 1; U = 2; } { int T[1 + ]; T[0]++; } }
