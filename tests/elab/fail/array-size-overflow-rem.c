/* expect: decl.array-size-overflow */
/* The remainder of the minimum by -1 overflows as the quotient does (C11
   6.5.5p6), so the size is not an integer constant expression; GCC:
   "overflow in constant expression", as for `/`. */
int c[(-2147483647 - 1) % -1 + 1];
