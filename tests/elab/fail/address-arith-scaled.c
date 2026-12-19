/* expect: init.not-constant */
/* An address times 2 is not an address plus an offset (GCC: not
   constant). */
int x;
unsigned long g = (unsigned long)&x * 2;
