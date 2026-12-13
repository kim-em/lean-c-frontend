/* expect: decl.array-size-overflow count 1 */
int a[(int)0x7fffffff + 1];
