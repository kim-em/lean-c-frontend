/* expect: decl.array-size-overflow */
/* Shifting a negative value left is undefined (C11 6.5.7p4). */
int c[(-1 << 1) == -2 ? 1 : -1];
