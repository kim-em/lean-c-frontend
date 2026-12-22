/* expect: init.not-constant */
/* The truth of an address plus an offset computed as an integer (GCC: not
   computable at load time). */
int x;
unsigned long g = (unsigned long)&x + 3 == 0;
