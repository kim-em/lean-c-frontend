/* expect-ub: indeterminate-read */
/* A statement expression that GCC folds to the lvalue `x`, past a marked
   `sizeof`, is kept as a value that reads `x`, without taking `x`'s
   address: `x` could have been declared `register`, so reading it
   uninitialised is undefined (C11 6.3.2.1p2; #447 review). */
int main(void) { int n = 0; unsigned char x; (void)({ (sizeof(int (*)[++n]), x); }); return n; }
