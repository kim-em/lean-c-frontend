/* A declaration with external linkage of a builtin's name after a call of
   the builtin (#477): the --emit=c output, which declares it first, renames
   it, keeping its symbol, so that its call stays the builtin. */
static int f(unsigned v) { return __builtin_popcount(v); }
long __builtin_popcount(unsigned);
int main(void) { return f(3); }
