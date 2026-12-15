/* expect: conv.pointer-to-int -fpermissive */
/* gcc: makes integer from pointer without a cast */
/* On a lock-free atomic integer, x += p is one atomic read-modify-write,
   as in GCC (a compare-exchange loop on x86-64). */
_Atomic long x = 1;
long f(int *p) { return x += p; }
