/* expect: decl.array-size-overflow ub */
/* The remainder of LONG_MIN by -1 is undefined, as the quotient overflows
   (C17 6.5.5p6), at every signed width, so the size is not an integer
   constant expression (#66). GCC 11 to 15 warn here but, unlike for `int`,
   fold the size to 1. */
long a[1 + ((-9223372036854775807L - 1L) % -1L)];
