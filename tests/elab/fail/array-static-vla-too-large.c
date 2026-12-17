/* expect: decl.array-too-large */
/* A [static n] length larger than PTRDIFF_MAX with a variable length array
   element: GCC rejects the length ("size of array is too large"), so the
   minimum a parameter keeps (Param.outerBound) always fits in a long. */
int f(int n, int a[static ((unsigned __int128)1 << 65)][n]) { return a != 0; }
