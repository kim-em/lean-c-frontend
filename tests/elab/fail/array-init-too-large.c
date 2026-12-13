/* expect: decl.array-too-large count 1 gcc-c */
char a[] = { [0x7fffffffffffffff] = 1 };
