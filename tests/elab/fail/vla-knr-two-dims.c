/* expect: unsupported.vla-knr */
/* An old-style parameter of a pointer to a two-dimensional variable length
   array: not supported (STATUS.md). */
int f(n, p) int n; int (*p)[n][n]; { return (int)sizeof *p; }
