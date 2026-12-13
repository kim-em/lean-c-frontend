/* expect: decl.array-too-large count 1 */
char a[0x7fffffffffffffff][2];
