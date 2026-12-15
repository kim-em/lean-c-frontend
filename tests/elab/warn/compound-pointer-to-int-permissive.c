/* expect: conv.pointer-to-int -fpermissive */
/* gcc: makes integer from pointer without a cast */
/* With -fpermissive, an integer += a pointer is x = (long)(p + x), with a
   warning, as GCC does (#91). */
long f(int *p) { long x = 1; x += p; return x; }
