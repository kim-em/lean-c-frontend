/* expect: expr.pointer-arith */
/* Both operands of a pointer subtraction point to complete types (C11
   6.5.6p3), even when the types are compatible. */
int f(int (*p)[1], int (*q)[]) { return p - q; }
