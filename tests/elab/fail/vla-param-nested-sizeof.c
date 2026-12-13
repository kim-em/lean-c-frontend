/* expect: unsupported.vla */
/* A variable length array type in the size expression of a parameter's
   declarator, evaluated on entry: not supported (STATUS.md). */
int f(int n, int (*a)[sizeof(int[n])]) { return (int)sizeof *a; }
