/* expect: profile.stmt-expr at 3:35 */
/* A compound literal that initialises an object of its type as a list. */
int f(void) { int x = (__typeof__(({ 1; }))){2}; return x; }
