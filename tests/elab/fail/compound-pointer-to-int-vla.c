/* expect: unsupported.int-plus-vla-pointer -fpermissive */
/* An integer += a pointer to a variable length array, which GCC accepts
   with -fpermissive, would scale by a size known at run time. */
void f(int n, int (*p)[n]) { long x = 1; x += p; (void)x; }
