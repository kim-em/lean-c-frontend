/* expect: decl.array-size-overflow */
/* GCC: "variably modified at file scope" (the size is not an integer
   constant expression, because its evaluation overflows). */
int c[2147483647 + 1 < 0 ? 1 : -1];
