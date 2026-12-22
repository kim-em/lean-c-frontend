/* expect-ub: incompatible-call */
/* GCC 14 forgets the parameters of an old-style definition of one of its
   built-in library functions (#389), so the later prototype `int abs(int)`
   is accepted; but the definition takes no arguments, so a call with one
   is undefined (C11 6.5.2.2p6). */
int abs() { return 42; }
int abs(int);
int main(void) { return abs(-5) == 42 ? 0 : 1; }
